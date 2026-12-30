/-
The integral: rules and techniques
(lesson `integral_rules_techniques`).

* Five kinds of integral: Riemann's sums and the definite integral
  (`HasRiemann`), which continuous and monotone functions have and
  Dirichlet's function has not (`dirichlet_no_integral`); primitives
  (`IsPrimitive`, `primitives_differ`); the improper integrals of the first
  and of the second kind (`HasFirstKind`, `HasSecondKind`); integrals with a
  parameter (`parameter_continuous`, `parameter_jump`).
* Newton and Leibniz in both directions (`area_is_primitive`,
  `newton_leibniz`), with the proofs of the lesson, and what fails without
  their hypotheses.
* Techniques: `substitution`, `by_parts`, partial fractions with their
  uniqueness (`partial_fractions`), a primitive in closed form for every
  rational function (`rational_primitive`), no primitive `R exp (-x²)` of
  `exp (-x²)` with a rational `R` (`gauss_no_rational`), and
  `t = tan (x / 2)` with its trap (`half_angle_trap`).
* Improper integrals: powers, `comparison`, `absolute_convergence`,
  `exp (-x²)` and `sin x / x`.
* What an integral measures: length as the least upper bound of the inscribed
  polygons (`curve_length`), volumes by slices, area in polar coordinates
  (`area_polar`), work, the law of areas and Kepler's third law
  (`kepler_third`).
* Separation of variables: the recipe as an equivalence (`separation`), one
  solution only, the examples, and the two warnings.
* The answers of the six exercises (`ex_…`).

`HasRiemann f a b I` says that Riemann's sums of `f` over `[a, b]` tend to
`I`. Mathlib's `∫ x in a..b, f x` is Lebesgue's integral; for a continuous or
a monotone `f` it is the same number (`riemann_continuous`,
`riemann_monotone`).
-/
import Mathlib

namespace IntroIntegral

open MeasureTheory Set Filter Topology Real

/-! ## Riemann's sums: the definite integral -/

/-- A cut of `[a, b]` at the points `x 0 = a ≤ x 1 ≤ … ≤ x n = b`, with one
point `ξ k` chosen in every piece `[x k, x (k + 1)]`. -/
structure IsCut (a b : ℝ) (n : ℕ) (x ξ : ℕ → ℝ) : Prop where
  first : x 0 = a
  last : x n = b
  inside : ∀ k < n, x k ≤ ξ k ∧ ξ k ≤ x (k + 1)

/-- Riemann's sum: the heights `f (ξ k)` times the widths of the pieces. -/
def riemannSum (f : ℝ → ℝ) (n : ℕ) (x ξ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, f (ξ k) * (x (k + 1) - x k)

/-- The number `I` is the definite integral of `f` over `[a, b]`: Riemann's
sums come as close to `I` as one likes for all cuts into short pieces,
however the points `ξ k` are chosen. -/
def HasRiemann (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ n x ξ, IsCut a b n x ξ →
    (∀ k < n, x (k + 1) - x k < δ) → |riemannSum f n x ξ - I| < ε

/-- The cut into `n` equal pieces. -/
private noncomputable def even (a b : ℝ) (n k : ℕ) : ℝ :=
  a + k * ((b - a) / n)

private lemma even_step (a b : ℝ) (n k : ℕ) :
    even a b n (k + 1) - even a b n k = (b - a) / n := by
  simp only [even]
  push_cast
  ring

private lemma even_last (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    even a b n n = b := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [even]
  field_simp
  ring

private lemma even_cut {a b : ℝ} {n : ℕ} (hn : 0 < n) {ξ : ℕ → ℝ}
    (h : ∀ k < n, even a b n k ≤ ξ k ∧ ξ k ≤ even a b n (k + 1)) :
    IsCut a b n (even a b n) ξ :=
  ⟨by simp [even], even_last a b hn, h⟩

private lemma even_le {a b : ℝ} (hab : a ≤ b) (n k : ℕ) :
    even a b n k ≤ even a b n (k + 1) := by
  have h := even_step a b n k
  have : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) n.cast_nonneg
  linarith

private lemma exists_fine (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ (b - a) / n < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨n + 1, n.succ_pos, ?_⟩
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ h1]
  rw [div_lt_iff₀ hδ] at hn
  push_cast
  nlinarith

/-- A function has at most one definite integral over `[a, b]`. -/
theorem riemann_unique {f : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hI : HasRiemann f a b I) (hJ : HasRiemann f a b J) : I = J := by
  by_contra hne
  have hpos : 0 < |I - J| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    positivity
  obtain ⟨δ₁, h₁, H₁⟩ := hI _ hpos
  obtain ⟨δ₂, h₂, H₂⟩ := hJ _ hpos
  obtain ⟨n, hn, hs⟩ := exists_fine a b (lt_min h₁ h₂)
  have hc : IsCut a b n (even a b n) (even a b n) :=
    even_cut hn fun k _ => ⟨le_rfl, even_le hab n k⟩
  have e₁ := H₁ n _ _ hc fun k _ => by
    rw [even_step]; exact hs.trans_le (min_le_left _ _)
  have e₂ := H₂ n _ _ hc fun k _ => by
    rw [even_step]; exact hs.trans_le (min_le_right _ _)
  have h3 := abs_sub_le I (riemannSum f n (even a b n) (even a b n)) J
  rw [abs_sub_comm I (riemannSum _ _ _ _)] at h3
  linarith

/-- **A continuous function has a definite integral**, and it is the integral
of Mathlib, which is Lebesgue's. -/
theorem riemann_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    HasRiemann f a b (∫ x in a..b, f x) := by
  intro ε hε
  have hη : 0 < ε / (b - a + 1) := by
    have : 0 < b - a + 1 := by linarith
    positivity
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) _ hη
  refine ⟨δ, hδ, fun n x ξ hc hs => ?_⟩
  have hmono : ∀ k ≤ n, ∀ j ≤ k, x j ≤ x k := by
    intro k
    induction k with
    | zero => intro _ j hj; rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro hk j hj
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact (ih (by omega) j (by omega)).trans
          ((hc.inside k (by omega)).1.trans (hc.inside k (by omega)).2)
      · rw [le_antisymm hj h]
  have hmem : ∀ k ≤ n, x k ∈ Icc a b := fun k hk =>
    ⟨hc.first ▸ hmono k hk 0 (Nat.zero_le _), hc.last ▸ hmono n le_rfl k hk⟩
  have hsub : ∀ k < n, Icc (x k) (x (k + 1)) ⊆ Icc a b := fun k hk =>
    Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2
  have hle : ∀ k < n, x k ≤ x (k + 1) := fun k hk =>
    (hc.inside k hk).1.trans (hc.inside k hk).2
  have hint : ∀ k < n, IntervalIntegrable f volume (x k) (x (k + 1)) :=
    fun k hk => (hf.mono (by rw [uIcc_of_le (hle k hk)]; exact hsub k hk)
      ).intervalIntegrable
  have hsum : ∫ t in a..b, f t =
      ∑ k ∈ Finset.range n, ∫ t in x k..x (k + 1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, hc.first,
      hc.last]
  have hpiece : ∀ k ∈ Finset.range n,
      |f (ξ k) * (x (k + 1) - x k) - ∫ t in x k..x (k + 1), f t| ≤
        ε / (b - a + 1) * (x (k + 1) - x k) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have h1 : f (ξ k) * (x (k + 1) - x k) - ∫ t in x k..x (k + 1), f t =
        ∫ t in x k..x (k + 1), (f (ξ k) - f t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint k hk),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [h1, ← Real.norm_eq_abs]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x k) (b := x (k + 1)) (f := fun t => f (ξ k) - f t)
      (C := ε / (b - a + 1)) fun t ht => by
        rw [uIoc_of_le (hle k hk)] at ht
        have ht' : t ∈ Icc (x k) (x (k + 1)) := ⟨ht.1.le, ht.2⟩
        have hd : dist (ξ k) t < δ := by
          rw [Real.dist_eq]
          have := Set.abs_sub_le_of_uIcc_subset_uIcc (a := x k)
            (b := x (k + 1)) (c := ξ k) (d := t) (by
              rw [uIcc_of_le (hle k hk)]
              exact uIcc_subset_Icc (hc.inside k hk) ht')
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle k hk))] at this
          exact this.trans_lt (hs k hk)
        have := H _ (hsub k hk (hc.inside k hk)) _ (hsub k hk ht') hd
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact this.le
    rwa [abs_of_nonneg (sub_nonneg.2 (hle k hk))] at h2
  rw [riemannSum, hsum, ← Finset.sum_sub_distrib]
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpiece)
  rw [← Finset.mul_sum, Finset.sum_range_sub, hc.first, hc.last] at h3
  refine h3.trans_lt ?_
  have h4 : 0 < b - a + 1 := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ h4]
  nlinarith

/-! ### Which functions have a definite integral -/

private lemma cut_mono {a b : ℝ} {n : ℕ} {x ξ : ℕ → ℝ}
    (hc : IsCut a b n x ξ) : ∀ k ≤ n, ∀ j ≤ k, x j ≤ x k := by
  intro k
  induction k with
  | zero => intro _ j hj; rw [Nat.le_zero.1 hj]
  | succ k ih =>
    intro hk j hj
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega) j (by omega)).trans
        ((hc.inside k (by omega)).1.trans (hc.inside k (by omega)).2)
    · rw [le_antisymm hj h]

private lemma cut_mem {a b : ℝ} {n : ℕ} {x ξ : ℕ → ℝ}
    (hc : IsCut a b n x ξ) : ∀ k ≤ n, x k ∈ Icc a b := fun k hk =>
  ⟨hc.first ▸ cut_mono hc k hk 0 (Nat.zero_le _),
    hc.last ▸ cut_mono hc n le_rfl k hk⟩

private lemma cut_le {a b : ℝ} {n : ℕ} {x ξ : ℕ → ℝ}
    (hc : IsCut a b n x ξ) {k : ℕ} (hk : k < n) : x k ≤ x (k + 1) :=
  (hc.inside k hk).1.trans (hc.inside k hk).2

private lemma riemann_increasing {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    HasRiemann f a b (∫ x in a..b, f x) := by
  intro ε hε
  have hF : 0 ≤ f b - f a := sub_nonneg.2
    (hf (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)
  have hδ : 0 < ε / (f b - f a + 1) := by
    have : 0 < f b - f a + 1 := by linarith
    positivity
  refine ⟨_, hδ, fun n x ξ hc hs => ?_⟩
  have hsub : ∀ k < n, Icc (x k) (x (k + 1)) ⊆ Icc a b := fun k hk =>
    Icc_subset_Icc (cut_mem hc k hk.le).1 (cut_mem hc (k + 1) hk).2
  have hint : ∀ k < n, IntervalIntegrable f volume (x k) (x (k + 1)) :=
    fun k hk => (hf.mono (by
      rw [uIcc_of_le (cut_le hc hk)]; exact hsub k hk)).intervalIntegrable
  have hsum : ∫ t in a..b, f t =
      ∑ k ∈ Finset.range n, ∫ t in x k..x (k + 1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, hc.first,
      hc.last]
  have hpiece : ∀ k ∈ Finset.range n,
      |f (ξ k) * (x (k + 1) - x k) - ∫ t in x k..x (k + 1), f t| ≤
        ε / (f b - f a + 1) * (f (x (k + 1)) - f (x k)) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have hw := cut_le hc hk
    have hl : x k ∈ Icc a b := cut_mem hc k hk.le
    have hr : x (k + 1) ∈ Icc a b := cut_mem hc (k + 1) hk
    have hm := hsub k hk (hc.inside k hk)
    have h1 := hf hl hm (hc.inside k hk).1
    have h2 := hf hm hr (hc.inside k hk).2
    have h3 : f (x k) * (x (k + 1) - x k) ≤ ∫ t in x k..x (k + 1), f t := by
      have := intervalIntegral.integral_mono_on hw intervalIntegrable_const
        (hint k hk) fun t ht => hf hl (hsub k hk ht) ht.1
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have h4 : ∫ t in x k..x (k + 1), f t ≤
        f (x (k + 1)) * (x (k + 1) - x k) := by
      have := intervalIntegral.integral_mono_on hw (hint k hk)
        intervalIntegrable_const fun t ht => hf (hsub k hk ht) hr ht.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have h5 := hs k hk
    have h6 : 0 ≤ x (k + 1) - x k := sub_nonneg.2 hw
    have h7 : (x (k + 1) - x k) * (f (x (k + 1)) - f (x k)) ≤
        ε / (f b - f a + 1) * (f (x (k + 1)) - f (x k)) :=
      mul_le_mul_of_nonneg_right h5.le (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  rw [riemannSum, hsum, ← Finset.sum_sub_distrib]
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpiece)
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => f (x k)), hc.first,
    hc.last] at h3
  refine h3.trans_lt ?_
  have h4 : 0 < f b - f a + 1 := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ h4]
  nlinarith

/-- **A monotone function has a definite integral**, whether it increases or
decreases, and however many jumps it has. -/
theorem riemann_monotone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    HasRiemann f a b (∫ x in a..b, f x) := by
  rcases hf with hf | hf
  · exact riemann_increasing hab hf
  · intro ε hε
    obtain ⟨δ, hδ, H⟩ := riemann_increasing hab hf.neg ε hε
    refine ⟨δ, hδ, fun n x ξ hc hs => ?_⟩
    have h1 := H n x ξ hc hs
    have h2 : riemannSum (fun x => -f x) n x ξ = -riemannSum f n x ξ := by
      simp [riemannSum, Finset.sum_neg_distrib]
    have h3 : ∫ x in a..b, -f x = -∫ x in a..b, f x :=
      intervalIntegral.integral_neg
    rw [h3, h2, ← neg_sub', abs_neg] at h1
    exact h1

private lemma even_mem {a b : ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ∃ j < n, even a b n j ≤ t ∧ t ≤ even a b n (j + 1) := by
  by_contra h
  push Not at h
  have key : ∀ j ≤ n, even a b n j ≤ t := by
    intro j
    induction j with
    | zero => intro _; simpa [even] using ht.1
    | succ j ih => intro hj; exact (h j hj (ih (by omega))).le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := h m (by omega) (key m (by omega))
  rw [even_last a b hn] at h1
  exact absurd ht.2 (not_le.2 h1)

/-- A function with a definite integral over `[a, b]` is bounded there. -/
theorem riemann_bounded {f : ℝ → ℝ} {a b I : ℝ} (hab : a < b)
    (hI : HasRiemann f a b I) : ∃ M, ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨δ, hδ, H⟩ := hI 1 one_pos
  obtain ⟨n, hn, hs⟩ := exists_fine a b hδ
  set h : ℝ := (b - a) / n with hh
  have hpos : 0 < h := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (sub_pos.2 hab) this
  set S : ℝ := ∑ k ∈ Finset.range n, |f (even a b n k)| * h with hS
  refine ⟨(1 + |I| + S) / h, fun t ht => ?_⟩
  obtain ⟨j, hj, hjt⟩ := even_mem hn ht
  set ξ : ℕ → ℝ := Function.update (even a b n) j t with hξ
  have hc : IsCut a b n (even a b n) ξ := even_cut hn fun k _ => by
    rcases eq_or_ne k j with rfl | hkj
    · simpa [hξ] using hjt
    · simpa [hξ, hkj] using even_le hab.le n k
  have h1 := H n _ ξ hc fun k _ => by rw [even_step]; exact hs
  have h2 : riemannSum f n (even a b n) ξ =
      f t * h + ∑ k ∈ (Finset.range n).erase j, f (even a b n k) * h := by
    rw [riemannSum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)]
    congr 1
    · simp [hξ, even_step, hh]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [even_step, hξ, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h3 : |∑ k ∈ (Finset.range n).erase j, f (even a b n k) * h| ≤ S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hS]
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun k _ _ => mul_nonneg (abs_nonneg _) hpos.le)
    rw [abs_mul, abs_of_pos hpos]
  rw [le_div_iff₀ hpos]
  rw [h2] at h1
  have h4 : |f t| * h = |f t * h| := by rw [abs_mul, abs_of_pos hpos]
  rw [h4]
  have h5 := abs_sub_abs_le_abs_sub I 0
  rw [abs_lt] at h1
  rw [abs_le] at h3
  have h6 := neg_abs_le I
  have h7 := le_abs_self I
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- Dirichlet's function: `1` at the rational points, `0` at the others. -/
noncomputable def dirichlet : ℝ → ℝ :=
  (range ((↑) : ℚ → ℝ)).indicator fun _ => 1

private lemma dirichlet_rat (q : ℚ) : dirichlet q = 1 := by
  simp [dirichlet]

private lemma dirichlet_irrat {x : ℝ} (hx : Irrational x) :
    dirichlet x = 0 :=
  indicator_of_notMem hx _

/-- For Dirichlet's function every cut of `[a, b]` allows the sum `b - a`
(rational points) and the sum `0` (irrational points). -/
theorem dirichlet_sums {a b : ℝ} {n : ℕ} {x : ℕ → ℝ} (h0 : x 0 = a)
    (h1 : x n = b) (hx : ∀ k < n, x k ≤ x (k + 1)) :
    (∃ ξ, IsCut a b n x ξ ∧ riemannSum dirichlet n x ξ = b - a) ∧
    ∃ ξ, IsCut a b n x ξ ∧ riemannSum dirichlet n x ξ = 0 := by
  have hr : ∀ k, ∃ t, (k < n → x k ≤ t ∧ t ≤ x (k + 1)) ∧
      (k < n → dirichlet t * (x (k + 1) - x k) = x (k + 1) - x k) := by
    intro k
    by_cases hk : k < n
    · rcases (hx k hk).eq_or_lt with he | hl
      · exact ⟨x k, fun _ => ⟨le_rfl, he.le⟩, fun _ => by simp [← he]⟩
      · obtain ⟨q, hq⟩ := exists_rat_btwn hl
        exact ⟨q, fun _ => ⟨hq.1.le, hq.2.le⟩, fun _ => by
          rw [dirichlet_rat, one_mul]⟩
    · exact ⟨0, fun h => absurd h hk, fun h => absurd h hk⟩
  have hi : ∀ k, ∃ t, (k < n → x k ≤ t ∧ t ≤ x (k + 1)) ∧
      (k < n → dirichlet t * (x (k + 1) - x k) = 0) := by
    intro k
    by_cases hk : k < n
    · rcases (hx k hk).eq_or_lt with he | hl
      · exact ⟨x k, fun _ => ⟨le_rfl, he.le⟩, fun _ => by simp [← he]⟩
      · obtain ⟨r, hr, h2⟩ := exists_irrational_btwn hl
        exact ⟨r, fun _ => ⟨h2.1.le, h2.2.le⟩, fun _ => by
          rw [dirichlet_irrat hr, zero_mul]⟩
    · exact ⟨0, fun h => absurd h hk, fun h => absurd h hk⟩
  choose ξ hξ hξ' using hr
  choose η hη hη' using hi
  refine ⟨⟨ξ, ⟨h0, h1, hξ⟩, ?_⟩, ⟨η, ⟨h0, h1, hη⟩, ?_⟩⟩
  · rw [riemannSum, Finset.sum_congr rfl fun k hk =>
      hξ' k (Finset.mem_range.1 hk), Finset.sum_range_sub, h0, h1]
  · rw [riemannSum, Finset.sum_congr rfl fun k hk =>
      hη' k (Finset.mem_range.1 hk), Finset.sum_const_zero]

/-- **Dirichlet's function has no definite integral** in Riemann's sense. -/
theorem dirichlet_no_integral {a b : ℝ} (hab : a < b) :
    ¬∃ I, HasRiemann dirichlet a b I := by
  rintro ⟨I, hI⟩
  obtain ⟨δ, hδ, H⟩ := hI ((b - a) / 2) (by linarith)
  obtain ⟨n, hn, hs⟩ := exists_fine a b hδ
  obtain ⟨⟨ξ, hξ, h1⟩, ⟨η, hη, h2⟩⟩ := dirichlet_sums (a := a) (b := b)
    (n := n) (x := even a b n) (by simp [even]) (even_last a b hn)
    fun k _ => even_le hab.le n k
  have e1 := H n _ ξ hξ fun k _ => by rw [even_step]; exact hs
  have e2 := H n _ η hη fun k _ => by rw [even_step]; exact hs
  rw [h1, abs_lt] at e1
  rw [h2, abs_lt] at e2
  linarith [e1.1, e1.2, e2.1, e2.2]

/-- Lebesgue's integral of Dirichlet's function is `0`: the rational points
are countable, so they have length zero. -/
theorem dirichlet_lebesgue (a b : ℝ) : ∫ x in a..b, dirichlet x = 0 := by
  have h : dirichlet =ᵐ[volume] fun _ => 0 := by
    have hc : (range ((↑) : ℚ → ℝ)).Countable := countable_range _
    filter_upwards [hc.ae_notMem volume] with x hx
    exact indicator_of_notMem hx _
  rw [intervalIntegral.integral_congr_ae (h.mono fun x hx _ => hx)]
  simp

/-- `x ^ 2` on `[0, 1]`, cut into `n` equal pieces: the sums with the right
and with the left ends of the pieces, their values for `n = 10` and
`n = 100`, and the integral `1 / 3`. -/
theorem square_by_sums :
    (∀ n : ℕ, 0 < n → ∑ k ∈ Finset.range n,
      (((k : ℝ) + 1) / n) ^ 2 * (1 / n) =
        ((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)) ∧
    (∀ n : ℕ, 0 < n → ∑ k ∈ Finset.range n, ((k : ℝ) / n) ^ 2 * (1 / n) =
      ((n : ℝ) - 1) * (2 * n - 1) / (6 * n ^ 2)) ∧
    (((10 : ℝ) + 1) * (2 * 10 + 1) / (6 * 10 ^ 2) = 0.385 ∧
      ((10 : ℝ) - 1) * (2 * 10 - 1) / (6 * 10 ^ 2) = 0.285) ∧
    (((100 : ℝ) + 1) * (2 * 100 + 1) / (6 * 100 ^ 2) = 0.33835 ∧
      ((100 : ℝ) - 1) * (2 * 100 - 1) / (6 * 100 ^ 2) = 0.32835) ∧
    HasRiemann (fun x => x ^ 2) 0 1 (1 / 3) := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 =
      (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h' : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 =
      (m : ℝ) * (m - 1) * (2 * m - 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  refine ⟨fun n hn => ?_, fun n hn => ?_, by norm_num, by norm_num, ?_⟩
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    calc ∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n) ^ 2 * (1 / n)
        = ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * (1 / n ^ 3) :=
          Finset.sum_congr rfl fun k _ => by field_simp
      _ = _ := by rw [← Finset.sum_mul, h]; field_simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    calc ∑ k ∈ Finset.range n, ((k : ℝ) / n) ^ 2 * (1 / n)
        = ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * (1 / n ^ 3) :=
          Finset.sum_congr rfl fun k _ => by field_simp
      _ = _ := by rw [← Finset.sum_mul, h']; field_simp
  · have h := riemann_continuous (f := fun x : ℝ => x ^ 2) (a := 0) (b := 1)
      zero_le_one (by fun_prop)
    have h2 : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
      rw [integral_pow]; norm_num
    rwa [h2] at h

/-! ### Primitives: the indefinite integral -/

/-- `F` is a primitive of `f` on the interval `J`: `F′ = f` at every point of
`J` (at an end point that belongs to `J` the derivative is one-sided). -/
def IsPrimitive (F f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ x ∈ J, HasDerivWithinAt F (f x) J x

/-- **The indefinite integral.** On an interval `J` the primitives of `f` are
exactly the functions `F + C`, where `F` is one of them. -/
theorem primitives_differ {F G f : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hF : IsPrimitive F f J) :
    IsPrimitive G f J ↔ ∃ C, ∀ x ∈ J, G x = F x + C := by
  constructor
  · intro hG
    have key : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → G y - F y = G x - F x := by
      intro x hx y hy hxy
      have hs : Icc x y ⊆ J := hJ.out hx hy
      have hd : ∀ t ∈ J, HasDerivWithinAt (fun s => G s - F s) 0 J t := by
        intro t ht
        simpa using (hG t ht).fun_sub (hF t ht)
      refine constant_of_has_deriv_right_zero
        (fun t ht => ((hd t (hs ht)).continuousWithinAt).mono hs)
        (fun t ht => ?_) y (right_mem_Icc.2 hxy)
      have h1 := (hd t (hs (Ico_subset_Icc_self ht))).mono
        (s := Icc t y) ((Icc_subset_Icc_left ht.1).trans hs)
      exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2)
    rcases J.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨0, by simp⟩
    · refine ⟨G c - F c, fun x hx => ?_⟩
      rcases le_total c x with h | h
      · linarith [key c hc x hx h]
      · linarith [key x hx c hc h]
  · rintro ⟨C, hC⟩ x hx
    exact ((hF x hx).add_const C).congr hC (hC x hx)

/-- On the two half-lines together the constant may be different on each:
`ln |x|`, raised by `1` for `x > 0`, has the same derivative `1 / x` as
`ln |x|` at every `x ≠ 0`, but the difference is not a constant. -/
theorem two_constants :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => Real.log |x|) (1 / x) x) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt
      (fun x => Real.log |x| + if 0 < x then 1 else 0) (1 / x) x) ∧
    ¬∃ C, ∀ x : ℝ, x ≠ 0 →
      (Real.log |x| + if 0 < x then 1 else 0) = Real.log |x| + C := by
  have h : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun x => Real.log |x|) (1 / x) x := by
    intro x hx
    simpa [Real.log_abs] using Real.hasDerivAt_log hx
  refine ⟨h, fun x hx => ?_, ?_⟩
  · have hc : (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) =ᶠ[𝓝 x]
        fun _ => if 0 < x then 1 else 0 := by
      rcases lt_or_gt_of_ne hx with h0 | h0
      · filter_upwards [Iio_mem_nhds h0] with y hy
        have hy' : y < 0 := hy
        simp [not_lt.2 hy'.le, not_lt.2 h0.le]
      · filter_upwards [Ioi_mem_nhds h0] with y hy
        have hy' : 0 < y := hy
        simp [hy', h0]
    simpa using (h x hx).fun_add
      ((hasDerivAt_const x _).congr_of_eventuallyEq hc)
  · rintro ⟨C, hC⟩
    have h1 := hC 1 one_ne_zero
    have h2 := hC (-1) (by norm_num)
    norm_num at h1 h2
    linarith

/-! ### Improper integrals -/

/-- **First kind**: the integral of `f` over `[a, ∞)` is `I` if the definite
integrals over `[a, R]` exist and tend to `I` as `R` grows. -/
def HasFirstKind (f : ℝ → ℝ) (a I : ℝ) : Prop :=
  ∃ J : ℝ → ℝ, (∀ R ≥ a, HasRiemann f a R (J R)) ∧
    Tendsto J atTop (𝓝 I)

/-- **Second kind**: the integral of `f` over `(a, b]`, with the bad point
`a`, is `I` if the definite integrals over `[c, b]` exist and tend to `I` as
`c` goes down to `a`. -/
def HasSecondKind (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∃ J : ℝ → ℝ, (∀ c ∈ Ioc a b, HasRiemann f c b (J c)) ∧
    Tendsto J (𝓝[>] a) (𝓝 I)

/-- For a continuous function the first kind is the limit of the ordinary
integrals over `[a, R]`. -/
theorem first_kind_iff {f : ℝ → ℝ} {a I : ℝ}
    (hf : ContinuousOn f (Ici a)) : HasFirstKind f a I ↔
      Tendsto (fun R => ∫ x in a..R, f x) atTop (𝓝 I) := by
  have h : ∀ R ≥ a, HasRiemann f a R (∫ x in a..R, f x) := fun R hR =>
    riemann_continuous hR (hf.mono fun x hx => hx.1)
  constructor
  · rintro ⟨J, hJ, hI⟩
    refine hI.congr' ?_
    filter_upwards [eventually_ge_atTop a] with R hR
    exact riemann_unique hR (hJ R hR) (h R hR)
  · exact fun hI => ⟨_, h, hI⟩

/-- For a function continuous on `(a, b]` the second kind is the limit of the
ordinary integrals over `[c, b]`. -/
theorem second_kind_iff {f : ℝ → ℝ} {a b I : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioc a b)) : HasSecondKind f a b I ↔
      Tendsto (fun c => ∫ x in c..b, f x) (𝓝[>] a) (𝓝 I) := by
  have h : ∀ c ∈ Ioc a b, HasRiemann f c b (∫ x in c..b, f x) := fun c hc =>
    riemann_continuous hc.2 (hf.mono fun x hx => ⟨hc.1.trans_le hx.1, hx.2⟩)
  constructor
  · rintro ⟨J, hJ, hI⟩
    refine hI.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hab] with c hc
    exact riemann_unique hc.2 (hJ c hc) (h c hc)
  · exact fun hI => ⟨_, h, hI⟩

/-- An improper integral has at most one value. -/
theorem improper_unique {f : ℝ → ℝ} {a b I I' : ℝ} :
    (HasFirstKind f a I → HasFirstKind f a I' → I = I') ∧
    (a < b → HasSecondKind f a b I → HasSecondKind f a b I' → I = I') := by
  constructor
  · rintro ⟨J, hJ, hI⟩ ⟨J', hJ', hI'⟩
    refine tendsto_nhds_unique (hI.congr' ?_) hI'
    filter_upwards [eventually_ge_atTop a] with R hR
    exact riemann_unique hR (hJ R hR) (hJ' R hR)
  · rintro hab ⟨J, hJ, hI⟩ ⟨J', hJ', hI'⟩
    refine tendsto_nhds_unique (hI.congr' ?_) hI'
    filter_upwards [Ioc_mem_nhdsGT hab] with c hc
    exact riemann_unique hc.2 (hJ c hc) (hJ' c hc)

/-- **The other ends.** A bad point at the right end `b` and the interval
`(-∞, b]` need no new definitions: the mirror `x ↦ -x` brings them to the two
kinds above, and for a continuous `f` the value is again the limit of the
ordinary integrals. -/
theorem other_ends {f : ℝ → ℝ} {a b I : ℝ} :
    (a < b → ContinuousOn f (Ico a b) →
      (HasSecondKind (fun x => f (-x)) (-b) (-a) I ↔
        Tendsto (fun c => ∫ x in a..c, f x) (𝓝[<] b) (𝓝 I))) ∧
    (ContinuousOn f (Iic b) →
      (HasFirstKind (fun x => f (-x)) (-b) I ↔
        Tendsto (fun R => ∫ x in R..b, f x) atBot (𝓝 I))) := by
  constructor
  · intro hab hf
    have hc : ContinuousOn (fun x => f (-x)) (Ioc (-b) (-a)) :=
      hf.comp continuousOn_neg fun x hx =>
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [second_kind_iff (neg_lt_neg hab) hc]
    simp only [intervalIntegral.integral_comp_neg, neg_neg]
    constructor
    · intro h
      have h1 := h.comp (tendsto_neg_nhdsLT (a := b))
      simpa [Function.comp_def] using h1
    · intro h
      have h1 := h.comp (tendsto_neg_nhdsGT_neg (a := b))
      simpa [Function.comp_def] using h1
  · intro hf
    have hc : ContinuousOn (fun x => f (-x)) (Ici (-b)) :=
      hf.comp continuousOn_neg fun x (hx : -b ≤ x) =>
        (by linarith : -x ≤ b)
    rw [first_kind_iff hc]
    simp only [intervalIntegral.integral_comp_neg, neg_neg]
    constructor
    · intro h
      have h1 := h.comp tendsto_neg_atBot_atTop
      simpa [Function.comp_def] using h1
    · intro h
      have h1 := h.comp tendsto_neg_atTop_atBot
      simpa [Function.comp_def] using h1

/-! ### Newton and Leibniz -/

/-- The mean value of a continuous function is one of its values. -/
theorem mean_value_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, ∫ x in a..b, f x = f ξ * (b - a) := by
  obtain ⟨c, hc, h⟩ := exists_eq_interval_average hab.ne
    (by rwa [uIcc_of_le hab.le])
  rw [uIoo_of_le hab.le] at hc
  refine ⟨c, hc, ?_⟩
  rw [h, interval_average_eq_div, div_mul_cancel₀ _ (sub_pos.2 hab).ne']

/-- **Newton–Leibniz, first direction.** If `f` is continuous on the interval
`J`, the integral from a fixed point `c` to `x` is a primitive of `f` on
`J`. -/
theorem area_is_primitive {f : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hf : ContinuousOn f J) {c : ℝ} (hc : c ∈ J) :
    IsPrimitive (fun x => ∫ t in c..x, f t) f J := by
  intro x hx
  have hint : ∀ u ∈ J, ∀ v ∈ J, IntervalIntegrable f volume u v :=
    fun u hu v hv => (hf.mono (hJ.uIcc_subset hu hv)).intervalIntegrable
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 (hf x hx) ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with u hu hd
  rw [intervalIntegral.integral_interval_sub_left (hint c hc u hu)
    (hint c hc x hx), ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (hint x hx u hu) intervalIntegrable_const]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have ht' := uIoc_subset_uIcc ht
  have htJ : t ∈ J := hJ.uIcc_subset hx hu ht'
  have hdt : dist t x < δ := by
    have h1 := Set.abs_sub_left_of_mem_uIcc ht'
    rw [Real.dist_eq]
    exact h1.trans_lt hd
  exact (H htJ hdt).le

/-- **Newton–Leibniz, second direction.** Let `F` be continuous on `[a, b]`
with `F′ = f` inside. If `f` has a definite integral, it is `F b - F a`. -/
theorem newton_leibniz {F f : ℝ → ℝ} {a b I : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hI : HasRiemann f a b I) :
    I = F b - F a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [sub_self]
    refine riemann_unique le_rfl hI fun ε hε => ⟨1, one_pos,
      fun n x ξ hc _ => ?_⟩
    have h : ∀ k ∈ Finset.range n, f (ξ k) * (x (k + 1) - x k) = 0 := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h1 := cut_mem hc k hk.le
      have h2 := cut_mem hc (k + 1) hk
      rw [Icc_self, mem_singleton_iff] at h1 h2
      rw [h1, h2, sub_self, mul_zero]
    rw [riemannSum, Finset.sum_eq_zero h]
    simpa using hε
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hI ε hε
    obtain ⟨n, hn, hs⟩ := exists_fine a b hδ
    have hstep : ∀ k, even a b n k < even a b n (k + 1) := fun k => by
      have h1 := even_step a b n k
      have h2 : 0 < (b - a) / n :=
        div_pos (sub_pos.2 hlt) (by exact_mod_cast hn)
      linarith
    have hc0 : IsCut a b n (even a b n) (even a b n) :=
      even_cut hn fun k _ => ⟨le_rfl, (hstep k).le⟩
    have hsub : ∀ k < n, Icc (even a b n k) (even a b n (k + 1)) ⊆ Icc a b :=
      fun k hk => Icc_subset_Icc (cut_mem hc0 k hk.le).1
        (cut_mem hc0 (k + 1) hk).2
    have hm : ∀ k, ∃ t, k < n →
        t ∈ Ioo (even a b n k) (even a b n (k + 1)) ∧
        f t * (even a b n (k + 1) - even a b n k) =
          F (even a b n (k + 1)) - F (even a b n k) := by
      intro k
      by_cases hk : k < n
      · obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope F f (hstep k)
          (hF.mono (hsub k hk)) fun t ht => hd t
            ⟨(cut_mem hc0 k hk.le).1.trans_lt ht.1,
              ht.2.trans_le (cut_mem hc0 (k + 1) hk).2⟩
        refine ⟨t, fun _ => ⟨ht, ?_⟩⟩
        rw [h, div_mul_cancel₀ _ (sub_pos.2 (hstep k)).ne']
      · exact ⟨0, fun h => absurd h hk⟩
    choose ξ hξ using hm
    have hc : IsCut a b n (even a b n) ξ := even_cut hn fun k hk =>
      ⟨(hξ k hk).1.1.le, (hξ k hk).1.2.le⟩
    have h1 := H n _ ξ hc fun k _ => by rw [even_step]; exact hs
    have h2 : riemannSum f n (even a b n) ξ = F b - F a := by
      rw [riemannSum, Finset.sum_congr rfl fun k hk =>
        (hξ k (Finset.mem_range.1 hk)).2,
        Finset.sum_range_sub fun k => F (even a b n k), hc.first, hc.last]
    rw [h2, abs_sub_comm] at h1
    exact h1.le

/-- The same for a continuous `f`, with Mathlib's integral. -/
theorem newton_leibniz_continuous {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf : ContinuousOn f (Icc a b)) : ∫ x in a..b, f x = F b - F a :=
  newton_leibniz hab hF hd (riemann_continuous hab hf)

/-! ### Four warnings -/

private lemma sign_monotone : Monotone Real.sign := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
  rcases lt_trichotomy y 0 with hy | rfl | hy <;>
  simp_all [Real.sign_of_neg, Real.sign_of_pos] <;> linarith

/-- The sign function has a definite integral, `|x| - 1` over `[-1, x]`, and
this integral has no derivative at `0`, where the sign jumps. -/
theorem sign_integral :
    (∀ x : ℝ, -1 ≤ x → HasRiemann Real.sign (-1) x (|x| - 1)) ∧
    ¬DifferentiableAt ℝ (fun x : ℝ => |x| - 1) 0 := by
  constructor
  · intro x hx
    have hm : ∀ u v : ℝ, IntervalIntegrable Real.sign volume u v :=
      fun u v => (sign_monotone.monotoneOn _).intervalIntegrable
    have hneg : ∀ c : ℝ, -1 ≤ c → c ≤ 0 →
        ∫ t in (-1 : ℝ)..c, Real.sign t = -c - 1 := by
      intro c hc h0
      have : ∫ t in (-1 : ℝ)..c, Real.sign t = ∫ t in (-1 : ℝ)..c, -1 := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ t : ℝ, t ≠ 0 := by
          simp [ae_iff, measure_singleton]
        filter_upwards [hae] with t h1 ht
        rw [uIoc_of_le hc] at ht
        exact Real.sign_of_neg (lt_of_le_of_ne (ht.2.trans h0) h1)
      rw [this, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h := riemann_monotone hx
      (Or.inl (sign_monotone.monotoneOn (Icc (-1) x)))
    rcases le_total x 0 with h0 | h0
    · rw [hneg x hx h0] at h
      rwa [abs_of_nonpos h0]
    · have h1 : ∫ t in (0 : ℝ)..x, Real.sign t = ∫ t in (0 : ℝ)..x, 1 := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
        rw [uIoc_of_le h0] at ht
        exact Real.sign_of_pos ht.1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hm (-1) 0)
        (hm 0 x), hneg 0 (by norm_num) le_rfl, h1,
        intervalIntegral.integral_const, smul_eq_mul] at h
      rw [abs_of_nonneg h0]
      convert h using 1
      ring
  · intro h
    refine not_differentiableAt_abs_zero ?_
    simpa using h.add_const 1

/-- **Darboux.** A function with a primitive on an interval takes there every
value between two of its values, even where it is not continuous. -/
theorem darboux {F f : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hF : IsPrimitive F f J) : (f '' J).OrdConnected :=
  hJ.image_hasDerivWithinAt hF

/-- So the sign function has no primitive on `[-1, 1]`: it takes the values
`-1` and `1`, but not `1 / 2`. -/
theorem sign_no_primitive :
    ¬∃ F, IsPrimitive F Real.sign (Icc (-1) 1) := by
  rintro ⟨F, hF⟩
  have h1 : (-1 : ℝ) ∈ Real.sign '' Icc (-1) 1 :=
    ⟨-1, by norm_num, Real.sign_of_neg (by norm_num)⟩
  have h2 : (1 : ℝ) ∈ Real.sign '' Icc (-1) 1 :=
    ⟨1, by norm_num, Real.sign_of_pos one_pos⟩
  obtain ⟨c, -, hc⟩ := (darboux ordConnected_Icc hF).out h1 h2
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (-1) 1)
  rcases Real.sign_apply_eq c with h | h | h <;> rw [h] at hc <;>
    norm_num at hc

/-- A primitive without a definite integral: `F x = x ^ 2 * sin (1 / x ^ 2)`
(with `F 0 = 0`) has a derivative at every point, but the derivative is not
bounded near `0`. (In Lean `1 / 0 = 0`, so both formulas give `0` at
`x = 0`.) -/
theorem primitive_no_integral :
    let F : ℝ → ℝ := fun x => x ^ 2 * sin (1 / x ^ 2)
    let f : ℝ → ℝ := fun x =>
      2 * x * sin (1 / x ^ 2) - 2 / x * cos (1 / x ^ 2)
    F 0 = 0 ∧ f 0 = 0 ∧ (∀ x, HasDerivAt F (f x) x) ∧
      ¬∃ I, HasRiemann f 0 1 I := by
  intro F f
  refine ⟨by simp [F], by simp [f], fun x => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · have h0 : f 0 = 0 := by simp [f]
      rw [h0, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy
      have hy' : |y| < ε := by simpa [Real.dist_eq] using hy
      have h1 := Real.abs_sin_le_one (1 / y ^ 2)
      have h2 : F y - F 0 - (y - 0) • (0 : ℝ) = y ^ 2 * sin (1 / y ^ 2) := by
        simp [F]
      rw [h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, sub_zero]
      nlinarith [abs_nonneg y, abs_nonneg (sin (1 / y ^ 2)),
        mul_nonneg (abs_nonneg y) (abs_nonneg y)]
    · have h1 : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-(2 / x ^ 3)) x := by
        have := ((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx))
        convert this using 1
        · ext y; simp
        · field_simp
          norm_num
      have h2 := (hasDerivAt_pow 2 x).fun_mul h1.sin
      convert h2 using 1
      simp only [f]
      field_simp
      ring
  · rintro ⟨I, hI⟩
    obtain ⟨M, hM⟩ := riemann_bounded one_pos hI
    obtain ⟨n, hn⟩ := exists_nat_gt (M ^ 2)
    have hπ := Real.pi_gt_three
    set s : ℝ := √((n + 1 : ℕ) * (2 * π)) with hs
    have hs2 : s ^ 2 = (n + 1 : ℕ) * (2 * π) := Real.sq_sqrt (by positivity)
    have hs1 : 1 < s := by
      rw [hs, Real.lt_sqrt zero_le_one]
      push_cast
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hs0 : 0 < s := by linarith
    have hx := hM (1 / s) ⟨by positivity, by
      rw [div_le_one hs0]; exact hs1.le⟩
    have h1 : 1 / (1 / s) ^ 2 = (n + 1 : ℕ) * (2 * π) := by
      rw [← hs2]; field_simp
    have h2 : f (1 / s) = -(2 * s) := by
      simp only [f]
      rw [h1, Real.cos_nat_mul_two_pi]
      have : sin (((n + 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
        have := Real.sin_nat_mul_pi (2 * (n + 1))
        rw [← this]; congr 1; push_cast; ring
      rw [this]
      field_simp
      ring
    rw [h2, abs_neg, abs_of_pos (by positivity)] at hx
    have h3 : (n : ℝ) < s ^ 2 := by
      rw [hs2]; push_cast
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith

private lemma cont_inv_sq {s : Set ℝ} (h : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn (fun x : ℝ => 1 / x ^ 2) s := by
  intro x hx
  have h0 : x ^ 2 ≠ 0 := pow_ne_zero 2 (h x hx)
  exact ((continuousAt_const (y := (1 : ℝ))).div
    (continuousAt_id.pow 2) h0).continuousWithinAt

/-- `1 / u` is not continuous at `0`, whatever value it gets there. -/
private lemma inv_jump (v : ℝ) :
    ¬ContinuousAt (fun u : ℝ => if u = 0 then v else 1 / u) 0 := by
  intro h
  have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine not_tendsto_atTop_of_tendsto_nhds h1 ?_
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [ite_eq_right (ne_of_gt hu), one_div]

/-- Across a pole the formula `F b - F a` is worthless: `-1 / x` has the
derivative `1 / x ^ 2 > 0` for `x ≠ 0` and `F 1 - F (-1) = -2`. But no value
at `0` makes `-1 / x` continuous there, and `1 / x ^ 2` has no integral over
`(0, 1]`, not even an improper one. -/
theorem no_formula_across_zero :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => -1 / x) (1 / x ^ 2) x) ∧
    (∀ x : ℝ, x ≠ 0 → 0 < 1 / x ^ 2) ∧ (-1 : ℝ) / 1 - -1 / -1 = -2 ∧
    (∀ v : ℝ, ¬ContinuousAt (fun x => if x = 0 then v else -1 / x) 0) ∧
    ¬∃ I, HasSecondKind (fun x : ℝ => 1 / x ^ 2) 0 1 I := by
  have hd : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun x : ℝ => -1 / x) (1 / x ^ 2) x := by
    intro x hx
    have := (hasDerivAt_inv hx).fun_neg
    convert this using 1
    · ext y; rw [neg_div, one_div]
    · rw [neg_neg, one_div]
  refine ⟨hd, fun x hx => by positivity, by norm_num, fun v hv => ?_, ?_⟩
  · refine inv_jump (-v) (hv.neg.congr (Eventually.of_forall fun x => ?_))
    by_cases hx : x = 0
    · simp [hx]
    · simp only [Pi.neg_apply, ite_eq_right hx]
      rw [neg_div, neg_neg]
  rintro ⟨I, hI⟩
  rw [second_kind_iff one_pos (cont_inv_sq fun x hx => hx.1.ne')] at hI
  have h1 : (fun c : ℝ => ∫ x in c..1, 1 / x ^ 2) =ᶠ[𝓝[>] 0]
      fun c => c⁻¹ - 1 := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with c hc
    have h0 : ∀ x ∈ uIcc c 1, x ≠ 0 := fun x hx => by
      rw [uIcc_of_le hc.2] at hx; exact (hc.1.trans_le hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (h0 x hx)) (cont_inv_sq h0).intervalIntegrable]
    have := hc.1.ne'
    field_simp
    ring
  have h2 := hI.congr' h1
  have h3 : Tendsto (fun c : ℝ => c⁻¹ - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
  exact not_tendsto_atTop_of_tendsto_nhds h2 h3

/-! ## Rules and techniques -/

/-- **Rules** for functions `f`, `g` continuous on an interval `J` and
points `a`, `b`, `c` of `J`: linearity, additivity, reversed limits,
monotonicity and the triangle inequality. -/
theorem rules {f g : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hf : ContinuousOn f J) (hg : ContinuousOn g J) {a b c : ℝ} (ha : a ∈ J)
    (hb : b ∈ J) (hc : c ∈ J) (α β : ℝ) :
    (∫ x in a..b, (α * f x + β * g x) =
      α * (∫ x in a..b, f x) + β * ∫ x in a..b, g x) ∧
    ((∫ x in a..b, f x) + ∫ x in b..c, f x = ∫ x in a..c, f x) ∧
    (∫ x in b..a, f x = -∫ x in a..b, f x) ∧
    (a ≤ b → (∀ x ∈ Icc a b, f x ≤ g x) →
      ∫ x in a..b, f x ≤ ∫ x in a..b, g x) ∧
    (a ≤ b → |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x|) := by
  have hi : ∀ {h : ℝ → ℝ}, ContinuousOn h J → ∀ u ∈ J, ∀ v ∈ J,
      IntervalIntegrable h volume u v := fun h' u hu v hv =>
    (h'.mono (hJ.uIcc_subset hu hv)).intervalIntegrable
  refine ⟨?_, ?_, intervalIntegral.integral_symm a b, fun hab h => ?_,
    fun hab => intervalIntegral.abs_integral_le_integral_abs hab⟩
  · rw [intervalIntegral.integral_add ((hi hf a ha b hb).const_mul α)
      ((hi hg a ha b hb).const_mul β), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · exact intervalIntegral.integral_add_adjacent_intervals (hi hf a ha b hb)
      (hi hf b hb c hc)
  · exact intervalIntegral.integral_mono_on hab (hi hf a ha b hb)
      (hi hg a ha b hb) h

/-- The table of primitives, each line checked by differentiation. The powers
`x ^ r` are taken at every `x ≠ 0`, and at `0` for `r ≥ 0`; for a whole `r`
they are the usual powers also at negative `x`. -/
theorem table (x : ℝ) :
    (∀ r : ℝ, r ≠ -1 → x ≠ 0 ∨ 0 ≤ r →
      HasDerivAt (fun x => x ^ (r + 1) / (r + 1)) (x ^ r) x) ∧
    (x ≠ 0 → HasDerivAt (fun x => Real.log |x|) (1 / x) x) ∧
    (∀ k : ℝ, k ≠ 0 → HasDerivAt (fun x => exp (k * x) / k) (exp (k * x)) x ∧
      HasDerivAt (fun x => -cos (k * x) / k) (sin (k * x)) x ∧
      HasDerivAt (fun x => sin (k * x) / k) (cos (k * x)) x) ∧
    (cos x ≠ 0 → HasDerivAt tan (1 / cos x ^ 2) x) ∧
    (∀ a : ℝ, 0 < a →
      HasDerivAt (fun x => arctan (x / a) / a) (1 / (a ^ 2 + x ^ 2)) x ∧
      (|x| < a → HasDerivAt (fun x => arcsin (x / a))
        (1 / √(a ^ 2 - x ^ 2)) x) ∧
      HasDerivAt (fun x => Real.log (x + √(x ^ 2 + a ^ 2)))
        (1 / √(x ^ 2 + a ^ 2)) x ∧
      (|x| ≠ a → HasDerivAt
        (fun x => 1 / (2 * a) * Real.log |(a + x) / (a - x)|)
        (1 / (a ^ 2 - x ^ 2)) x)) := by
  refine ⟨fun r hr hx => ?_, fun hx => ?_, fun k hk => ⟨?_, ?_, ?_⟩,
    Real.hasDerivAt_tan, fun a ha => ⟨?_, fun hx => ?_, ?_, fun hx => ?_⟩⟩
  · have hr' : r + 1 ≠ 0 := fun h => hr (by linarith)
    have := (Real.hasDerivAt_rpow_const (p := r + 1)
      (hx.imp_right fun h => by linarith)).div_const (r + 1)
    convert this using 1
    rw [add_sub_cancel_right]
    field_simp
  · simpa [Real.log_abs] using Real.hasDerivAt_log hx
  · have := (((hasDerivAt_id x).const_mul k).exp).div_const k
    simp only [id, mul_one] at this
    rwa [mul_div_cancel_right₀ _ hk] at this
  · have := (((hasDerivAt_id x).const_mul k).cos).fun_neg.div_const k
    simp only [id, mul_one] at this
    convert this using 1
    field_simp
  · have := (((hasDerivAt_id x).const_mul k).sin).div_const k
    simp only [id, mul_one] at this
    rwa [mul_div_cancel_right₀ _ hk] at this
  · have := (((hasDerivAt_id x).div_const a).arctan).div_const a
    simp only [id] at this
    convert this using 1
    field_simp
  · have h1 := abs_lt.1 hx
    have h2 : 0 < a ^ 2 - x ^ 2 := by nlinarith
    have h3 : x / a ≠ -1 := by
      intro h; rw [div_eq_iff ha.ne'] at h; linarith
    have h4 : x / a ≠ 1 := by
      intro h; rw [div_eq_iff ha.ne'] at h; linarith
    have := (Real.hasDerivAt_arcsin h3 h4).comp x
      ((hasDerivAt_id x).div_const a)
    have h5 : 1 - (x / a) ^ 2 = (a ^ 2 - x ^ 2) / a ^ 2 := by field_simp
    have h6 := (Real.sqrt_pos.2 h2).ne'
    convert this using 1
    · rfl
    · rw [h5, Real.sqrt_div h2.le, Real.sqrt_sq ha.le]
      field_simp
  · have h1 : 0 < x ^ 2 + a ^ 2 := by positivity
    have h2 : 0 < x + √(x ^ 2 + a ^ 2) := by
      have h3 : |x| < √(x ^ 2 + a ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
      linarith [neg_abs_le x]
    have h4 := ((hasDerivAt_pow 2 x).add_const (a ^ 2)).sqrt h1.ne'
    have h5 := ((hasDerivAt_id x).fun_add h4).log h2.ne'
    simp only [id] at h5
    convert h5 using 1
    have := (Real.sqrt_pos.2 h1).ne'
    have := h2.ne'
    field_simp
    simp
    ring
  · have h1 : a - x ≠ 0 := by
      intro h; apply hx; rw [← sub_eq_zero.1 h, abs_of_pos ha]
    have h2 : a + x ≠ 0 := by
      intro h; apply hx
      rw [show x = -a by linarith, abs_neg, abs_of_pos ha]
    have h3 : a ^ 2 - x ^ 2 ≠ 0 := by
      rw [show a ^ 2 - x ^ 2 = (a - x) * (a + x) by ring]
      exact mul_ne_zero h1 h2
    have h4 := (((hasDerivAt_id x).const_add a).fun_div
      ((hasDerivAt_id x).const_sub a) h1).log (div_ne_zero h2 h1)
    have h5 := h4.const_mul (1 / (2 * a))
    simp only [id] at h5
    simp only [Real.log_abs]
    convert h5 using 1
    field_simp
    ring

/-- A function `φ` under its own derivative: `φ′ / φ` has the primitive
`ln |φ|` where `φ ≠ 0`. For example `2 x / (1 + x²)` has the primitive
`ln (1 + x²)`. -/
theorem log_of_function {φ : ℝ → ℝ} {φ' x : ℝ} (h : HasDerivAt φ φ' x)
    (h0 : φ x ≠ 0) : HasDerivAt (fun x => Real.log |φ x|) (φ' / φ x) x ∧
    ∀ x : ℝ, HasDerivAt (fun x => Real.log (1 + x ^ 2))
      (2 * x / (1 + x ^ 2)) x := by
  refine ⟨by simpa [Real.log_abs] using h.log h0, fun x => ?_⟩
  have := ((hasDerivAt_pow 2 x).const_add 1).log
    (by positivity : 1 + x ^ 2 ≠ 0)
  simpa using this

/-- **Substitution.** If `φ` has a continuous derivative on `[a, b]` and `f`
is continuous on the values of `φ`, then
`∫ f (φ t) φ′ t dt = ∫ f x dx`, from `φ a` to `φ b`. The function `φ` need not
be monotone. -/
theorem substitution {f φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Icc a b)) (hf : ContinuousOn f (φ '' Icc a b)) :
    ∫ t in a..b, f (φ t) * φ' t = ∫ x in φ a..φ b, f x := by
  rw [← uIcc_of_le hab] at hφ hφ' hf
  refine intervalIntegral.integral_comp_mul_deriv'' hφ (fun t ht => ?_) hφ' hf
  rw [min_eq_left hab, max_eq_right hab] at ht
  exact (hd t ht).hasDerivWithinAt

/-- A substitution that is not allowed: `x = 1 / u` is not continuous at
`u = 0`, inside `[-1, 1]`, whatever value it gets there. The integral of
`1 / (1 + x ^ 2)` is `π / 2`; the new integrand is `-1 / (1 + u ^ 2)`, the
limits are again `-1` and `1`, and the result `-π / 2` is false. -/
theorem substitution_fails :
    ∫ x in (-1 : ℝ)..1, 1 / (1 + x ^ 2) = π / 2 ∧
    (∀ u : ℝ, u ≠ 0 → HasDerivAt (fun u : ℝ => 1 / u) (-1 / u ^ 2) u ∧
      1 / (1 + (1 / u) ^ 2) * (-1 / u ^ 2) = -1 / (1 + u ^ 2)) ∧
    (∀ v : ℝ, ¬ContinuousAt (fun u => if u = 0 then v else 1 / u) 0) ∧
    (1 : ℝ) / -1 = -1 ∧ (1 : ℝ) / 1 = 1 ∧
    ∫ u in (-1 : ℝ)..1, -1 / (1 + u ^ 2) = -(π / 2) := by
  have h : ∫ x in (-1 : ℝ)..1, 1 / (1 + x ^ 2) = π / 2 := by
    rw [integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_neg,
      Real.arctan_one]
    ring
  refine ⟨h, fun u hu => ⟨?_, ?_⟩, inv_jump, by norm_num, by norm_num, ?_⟩
  · have := hasDerivAt_inv hu
    convert this using 1
    · ext y; rw [one_div]
    · rw [neg_div, one_div]
  · field_simp
    ring
  · rw [← h, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ => neg_div _ _

/-- **Work is the change of kinetic energy**: along a motion `x t` with
velocity `v t` under the force `F`, the integral of the force over the path
from `x 0` to `x T` is the change of `m v² / 2`. It is the substitution
`x = x t`, and the motion may turn back. -/
theorem work_energy {F x v : ℝ → ℝ} {m T : ℝ} (hT : 0 ≤ T)
    (hF : Continuous F) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt (fun t => m * v t) (F (x t)) t) :
    ∫ s in x 0..x T, F s = m * v T ^ 2 / 2 - m * v 0 ^ 2 / 2 := by
  have hxc : Continuous x :=
    continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 : ∀ t, F (x t) = 0 := fun t => by
      have h1 := hv t
      simp only [zero_mul] at h1
      exact (h1.unique (hasDerivAt_const t 0))
    have h2 : ∫ s in x 0..x T, F s = ∫ s in x 0..x T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      obtain ⟨t, -, rfl⟩ := intermediate_value_uIcc hxc.continuousOn hs
      exact h0 t
    rw [h2]
    simp
  · have hv' : ∀ t, HasDerivAt v (F (x t) / m) t := fun t => by
      have := (hv t).div_const m
      simpa [mul_div_cancel_left₀ _ hm] using this
    have hvc : Continuous v :=
      continuous_iff_continuousAt.2 fun t => (hv' t).continuousAt
    rw [← substitution hT hxc.continuousOn (fun t _ => hx t)
      hvc.continuousOn hF.continuousOn]
    refine newton_leibniz_continuous (F := fun t => m * v t ^ 2 / 2) hT
      (by fun_prop) (fun t _ => ?_) (by fun_prop)
    have := (((hv' t).fun_pow 2).const_mul m).div_const 2
    convert this using 1
    field_simp
    norm_num
    ring

/-- The quarter of the unit disc by `x = sin t`. The integrals of `cos² t`
and `sin² t` over `[0, π / 2]` are equal. -/
theorem quarter_disc : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 ∧
    ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = ∫ t in 0..π / 2, cos t ^ 2 ∧
    ∫ t in 0..π / 2, sin t ^ 2 = ∫ t in 0..π / 2, cos t ^ 2 := by
  have h : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = ∫ t in 0..π / 2, cos t ^ 2 := by
    have hs := substitution (f := fun x : ℝ => √(1 - x ^ 2)) (φ := sin)
      (φ' := cos) (a := 0) (b := π / 2) (by positivity) (by fun_prop)
      (fun t _ => Real.hasDerivAt_sin t) (by fun_prop) (by fun_prop)
    rw [Real.sin_zero, Real.sin_pi_div_two] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by positivity)] at ht
    have h0 : 0 ≤ cos t := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have h1 : 1 - sin t ^ 2 = cos t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    simp only [h1, Real.sqrt_sq h0]
    ring
  refine ⟨?_, h, ?_⟩
  · rw [h, integral_cos_sq]
    simp
    ring
  · rw [integral_cos_sq, integral_sin_sq]
    simp

/-- **Integration by parts** for functions with continuous derivatives. -/
theorem by_parts {u v u' v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdu : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hdv : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc a b)) (hv' : ContinuousOn v' (Icc a b)) :
    ∫ x in a..b, u x * v' x =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
  rw [← uIcc_of_le hab] at hu hv hu' hv'
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv
    ?_ ?_ hu'.intervalIntegrable hv'.intervalIntegrable <;>
  rw [min_eq_left hab, max_eq_right hab] <;> assumption

/-- `x eˣ` by parts: the primitive `(x - 1) eˣ` and the integral `1`. On
`[0, 1]` the function lies between `x (1 + x)` and `e x`, and their integrals
are `5 / 6` and `e / 2 = 1.36`. -/
theorem x_exp :
    (∀ x : ℝ, HasDerivAt (fun x => (x - 1) * exp x) (x * exp x) x) ∧
    ∫ x in (0 : ℝ)..1, x * exp x = 1 ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      x * (1 + x) ≤ x * exp x ∧ x * exp x ≤ exp 1 * x) ∧
    ∫ x in (0 : ℝ)..1, x * (1 + x) = 5 / 6 ∧
    ∫ x in (0 : ℝ)..1, exp 1 * x = exp 1 / 2 ∧
    1.355 < exp 1 / 2 ∧ exp 1 / 2 < 1.365 := by
  have h : ∀ x : ℝ, HasDerivAt (fun x => (x - 1) * exp x) (x * exp x) x := by
    intro x
    have := ((hasDerivAt_id x).sub_const 1).fun_mul (Real.hasDerivAt_exp x)
    simp only [id] at this
    convert this using 1
    ring
  refine ⟨h, ?_, fun x hx => ⟨?_, ?_⟩, ?_, ?_,
    by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩
  · rw [newton_leibniz_continuous zero_le_one (by fun_prop) (fun x _ => h x)
      (by fun_prop)]
    norm_num
  · exact mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp x]) hx.1
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx.2) hx.1
  · have h1 : ∀ x : ℝ, HasDerivAt (fun x => x ^ 2 / 2 + x ^ 3 / 3)
        (x * (1 + x)) x := by
      intro x
      have := ((hasDerivAt_pow 2 x).div_const 2).fun_add
        ((hasDerivAt_pow 3 x).div_const 3)
      convert this using 1
      push_cast
      ring
    rw [newton_leibniz_continuous zero_le_one (by fun_prop) (fun x _ => h1 x)
      (by fun_prop)]
    norm_num
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring

/-- `ln x` by parts, with `1` as the second factor: the primitive is
`x ln x - x`. -/
theorem log_primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * Real.log x - x) (Real.log x) x := by
  have := ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx.ne')).fun_sub
    (hasDerivAt_id x)
  simp only [id] at this
  convert this using 1
  field_simp
  ring

/-! ### Partial fractions -/

section PartialFractions

open Polynomial

/-- **The real polynomials that cannot be split**: a monic real polynomial is
irreducible exactly if it is `X - a` or `X² + b X + c` with `b² < 4 c`. -/
theorem real_factors {q : ℝ[X]} (hq : q.Monic) : Irreducible q ↔
    (∃ a : ℝ, q = X - C a) ∨
      ∃ b c : ℝ, b ^ 2 < 4 * c ∧ q = X ^ 2 + C b * X + C c := by
  constructor
  · intro hi
    have h1 := hi.natDegree_pos
    have h2 := hi.natDegree_le_two
    rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with h | h
    · refine Or.inl ⟨-q.coeff 0, ?_⟩
      rw [C_neg, sub_neg_eq_add]
      exact hq.eq_X_add_C h
    · refine Or.inr ⟨q.coeff 1, q.coeff 0, ?_, ?_⟩
      · by_contra hD
        have hD := not_lt.1 hD
        set r := (-q.coeff 1 + √(q.coeff 1 ^ 2 - 4 * q.coeff 0)) / 2 with hr
        have hs := Real.sq_sqrt (sub_nonneg.2 hD)
        have hroot : q.IsRoot r := by
          have h3 : q.coeff 2 = 1 := by rw [← h]; exact hq.coeff_natDegree
          rw [IsRoot.def, eval_eq_sum_range, h]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3]
          rw [hr]
          nlinarith
        have h4 := degree_eq_one_of_irreducible_of_root hi hroot
        rw [degree_eq_natDegree hq.ne_zero, h] at h4
        norm_num at h4
      · have h3 : q.coeff 2 = 1 := by rw [← h]; exact hq.coeff_natDegree
        have h4 := eq_quadratic_of_degree_le_two
          (natDegree_le_iff_degree_le.1 h.le)
        rw [h3, C_1, one_mul] at h4
        exact h4
  · rintro (⟨a, rfl⟩ | ⟨b, c, hD, rfl⟩)
    · exact irreducible_X_sub_C a
    · have hd : (X ^ 2 + C b * X + C c : ℝ[X]).natDegree = 2 := by
        compute_degree!
      rw [hq.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd])
        (by rw [hd]; norm_num)]
      refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
      have h := (mem_roots'.1 hx).2
      simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X,
        eval_C] at h
      nlinarith [sq_nonneg (2 * x + b)]

/-- Every real polynomial is a number times a product of powers of different
factors of these two kinds. -/
theorem real_factorization (Q : ℝ[X]) :
    ∃ (s : Finset ℝ[X]) (n : ℝ[X] → ℕ),
      Q = C Q.leadingCoeff * ∏ q ∈ s, q ^ n q ∧
      ∀ q ∈ s, q.Monic ∧ n q ≠ 0 ∧ ((∃ a : ℝ, q = X - C a) ∨
        ∃ b c : ℝ, b ^ 2 < 4 * c ∧ q = X ^ 2 + C b * X + C c) := by
  classical
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors Q).toFinset, fun q =>
    (UniqueFactorizationMonoid.normalizedFactors Q).count q, ?_,
    fun q hq => ?_⟩
  · conv_lhs => rw [← leadingCoeff_mul_prod_normalizedFactors Q]
    rw [Finset.prod_multiset_count]
  · have hq := Multiset.mem_toFinset.1 hq
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hm : q.Monic := by
      rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
      exact monic_normalize hi.ne_zero
    exact ⟨hm, Multiset.count_ne_zero.2 hq, (real_factors hm).1 hi⟩

private lemma fractions_mul {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {q : ι → ℝ[X]} {n : ι → ℕ} (S : ℝ[X]) (r : (i : ι) → Fin (n i) → ℝ[X])
    {x : ℝ} (hx : ∀ i ∈ s, (q i).eval x ≠ 0) :
    (S.eval x + ∑ i ∈ s, ∑ j, (r i j).eval x / (q i).eval x ^ (j.val + 1)) *
      ∏ i ∈ s, (q i).eval x ^ n i =
    (S * ∏ i ∈ s, q i ^ n i + ∑ i ∈ s, ∑ j : Fin (n i),
      r i j.rev * q i ^ j.val * ∏ k ∈ s.erase i, q k ^ n k).eval x := by
  rw [add_mul, Finset.sum_mul, eval_add, eval_mul, eval_prod,
    eval_finsetSum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_mul, eval_finsetSum, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (q i).eval x ^ n i =
        (q i).eval x ^ j.val * (q i).eval x ^ (j.rev.val + 1) := by
      rw [← pow_add]
      congr 1
      have := j.isLt
      rw [Fin.val_rev]
      omega
    rw [Fin.revPerm_apply, ← Finset.mul_prod_erase s _ hi, h]
    simp only [eval_mul, eval_pow, eval_prod]
    have h0 := pow_ne_zero (j.rev.val + 1) (hx i hi)
    field_simp

private lemma fractions_coprime {ι : Type*} {s : Finset ι} {q : ι → ℝ[X]}
    (hm : ∀ i ∈ s, (q i).Monic) (hi : ∀ i ∈ s, Irreducible (q i))
    (hne : ∀ i ∈ s, ∀ j ∈ s, q i = q j → i = j) :
    Set.Pairwise (s : Set ι) fun i j => IsCoprime (q i) (q j) := by
  intro i his j hjs hij
  refine (hi i his).coprime_iff_not_dvd.2 fun hdvd => hij ?_
  have := (hi i his).associated_of_dvd (hi j hjs) hdvd
  exact hne i his j hjs (eq_of_monic_of_associated (hm i his) (hm j hjs) this)

private lemma fractions_exist {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P : ℝ[X]) {q : ι → ℝ[X]} (hm : ∀ i ∈ s, (q i).Monic)
    (hi : ∀ i ∈ s, Irreducible (q i))
    (hne : ∀ i ∈ s, ∀ j ∈ s, q i = q j → i = j) (n : ι → ℕ) :
    ∃ (S : ℝ[X]) (r : (i : ι) → Fin (n i) → ℝ[X]),
      (∀ i ∈ s, ∀ j, (r i j).degree < (q i).degree) ∧
      ∀ x, (∀ i ∈ s, (q i).eval x ≠ 0) →
        P.eval x / ∏ i ∈ s, (q i).eval x ^ n i =
          S.eval x + ∑ i ∈ s, ∑ j,
            (r i j).eval x / (q i).eval x ^ (j.val + 1) := by
  obtain ⟨S, r, hr, h⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow P hm
    (fractions_coprime hm hi hne) n
  refine ⟨S, fun i j => r i j.rev, fun i hi j => hr i hi j.rev,
    fun x hx => ?_⟩
  have h0 : ∏ i ∈ s, (q i).eval x ^ n i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hx i hi)
  rw [div_eq_iff h0, fractions_mul S (fun i j => r i j.rev) hx]
  simp only [Fin.rev_rev]
  rw [← h]

/-- **Partial fractions.** Let the denominator be `∏ (q i) ^ (n i)` with
different monic irreducible real polynomials `q i`; their degree is at most
`2`. Every polynomial `P` divided by it is, in exactly one way, a polynomial
plus fractions `R i j / (q i) ^ (j + 1)`, `j < n i`, whose numerators have
smaller degree than `q i`. -/
theorem partial_fractions {m : ℕ} (P : ℝ[X]) {q : Fin m → ℝ[X]}
    (hm : ∀ i, (q i).Monic) (hi : ∀ i, Irreducible (q i))
    (hne : Function.Injective q) (n : Fin m → ℕ) :
    (∀ i, (q i).degree ≤ 2) ∧
    ∃! F : ℝ[X] × ((i : Fin m) → Fin (n i) → ℝ[X]),
      (∀ i j, (F.2 i j).degree < (q i).degree) ∧
      ∀ x, (∀ i, (q i).eval x ≠ 0) →
        P.eval x / ∏ i, (q i).eval x ^ n i = F.1.eval x +
          ∑ i, ∑ j, (F.2 i j).eval x / (q i).eval x ^ (j.val + 1) := by
  refine ⟨fun i => (hi i).degree_le_two, ?_⟩
  obtain ⟨S, r, hr, h⟩ := fractions_exist (s := Finset.univ) P
    (fun i _ => hm i) (fun i _ => hi i) (fun i _ j _ hij => hne hij) n
  refine ⟨⟨S, r⟩, ⟨fun i j => hr i (Finset.mem_univ i) j,
    fun x hx => h x fun i _ => hx i⟩, ?_⟩
  rintro ⟨S', r'⟩ ⟨hr', h'⟩
  have hp : S' * ∏ i, q i ^ n i + ∑ i, ∑ j : Fin (n i),
      r' i j.rev * q i ^ j.val * ∏ k ∈ Finset.univ.erase i, q k ^ n k =
      S * ∏ i, q i ^ n i + ∑ i, ∑ j : Fin (n i),
      r i j.rev * q i ^ j.val * ∏ k ∈ Finset.univ.erase i, q k ^ n k := by
    refine eq_of_infinite_eval_eq _ _ ?_
    have hfin : {x | (∏ i, q i).eval x = 0}.Finite := by
      have h0 : ∏ i, q i ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => (hm i).ne_zero
      exact (finite_setOfPred_isRoot h0)
    refine hfin.infinite_compl.mono fun x hx => ?_
    have hx' : ∀ i ∈ Finset.univ, (q i).eval x ≠ 0 := by
      have : (∏ i, q i).eval x ≠ 0 := hx
      rw [eval_prod] at this
      exact Finset.prod_ne_zero_iff.1 this
    rw [Set.mem_ofPred_eq, ← fractions_mul S' r' hx', ← fractions_mul S r hx']
    rw [← h x hx', ← h' x fun i => hx' i (Finset.mem_univ i)]
  obtain ⟨hS, hR⟩ := quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
    (fun i _ => hm i) (fractions_coprime (fun i _ => hm i) (fun i _ => hi i)
      fun i _ j _ hij => hne hij) (fun i _ j => hr' i j.rev)
    (fun i _ j => hr i (Finset.mem_univ i) j.rev) hp
  refine Prod.ext hS (funext fun i => funext fun j => ?_)
  have := congrFun (hR i (Finset.mem_univ i)) j.rev
  simpa using this

/-- Functions in closed form: sums of rational functions, of logarithms
`A ln |p x|` of polynomials and of arctangents `A arctan (a x + b)`. -/
inductive RatLogArctan : (ℝ → ℝ) → Prop
  | ratio (P Q : ℝ[X]) : RatLogArctan fun x => P.eval x / Q.eval x
  | log (A : ℝ) (p : ℝ[X]) :
      RatLogArctan fun x => A * Real.log |p.eval x|
  | arctan (A a b : ℝ) : RatLogArctan fun x => A * Real.arctan (a * x + b)
  | add {F G : ℝ → ℝ} : RatLogArctan F → RatLogArctan G →
      RatLogArctan fun x => F x + G x

private lemma RatLogArctan.smul {F : ℝ → ℝ} (hF : RatLogArctan F) (k : ℝ) :
    RatLogArctan fun x => k * F x := by
  induction hF with
  | ratio P Q =>
    convert RatLogArctan.ratio (C k * P) Q using 2 with x
    rw [eval_mul, eval_C, mul_div_assoc]
  | log A p =>
    convert RatLogArctan.log (k * A) p using 2 with x
    ring
  | arctan A a b =>
    convert RatLogArctan.arctan (k * A) a b using 2 with x
    ring
  | add _ _ h1 h2 =>
    convert h1.add h2 using 2 with x
    ring

private lemma RatLogArctan.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, RatLogArctan (F i)) :
    RatLogArctan fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert RatLogArctan.ratio 0 0 using 2 with x
    simp
  | insert i s hi ih =>
    convert (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) using 2 with x
    rw [Finset.sum_insert hi]

private lemma poly_primitive (S : ℝ[X]) :
    ∃ T : ℝ[X], derivative T = S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨T, rfl⟩ := hp
    obtain ⟨U, rfl⟩ := hq
    exact ⟨T + U, derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    congr 1
    push_cast
    field_simp

/-- The step that lowers a power of `q = x² + b x + c`, `D = 4 c - b²`: the
derivative of `(2 x + b) / (j D q ^ j)` is
`1 / q ^ (j + 1) - (4 j - 2) / (j D) · 1 / q ^ j`. -/
theorem lower_power {b c : ℝ} (hD : b ^ 2 < 4 * c) {j : ℕ} (hj : 1 ≤ j)
    (x : ℝ) : HasDerivAt
      (fun x => (2 * x + b) /
        (j * (4 * c - b ^ 2) * (x ^ 2 + b * x + c) ^ j))
      (1 / (x ^ 2 + b * x + c) ^ (j + 1) -
        (4 * j - 2) / (j * (4 * c - b ^ 2)) / (x ^ 2 + b * x + c) ^ j) x := by
  have hq : 0 < x ^ 2 + b * x + c := by nlinarith [sq_nonneg (2 * x + b)]
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hD0 : 4 * c - b ^ 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x => x ^ 2 + b * x + c) (2 * x + b) x := by
    have := ((hasDerivAt_pow 2 x).fun_add
      ((hasDerivAt_id x).const_mul b)).add_const c
    simpa using this
  have h2 := (((hasDerivAt_id x).const_mul 2).add_const b).fun_div
    ((h1.fun_pow j).const_mul ((j : ℝ) * (4 * c - b ^ 2)))
    (mul_ne_zero (mul_ne_zero hj0 hD0) (pow_ne_zero _ hq.ne'))
  simp only [id] at h2
  convert h2 using 1
  have key : (2 * x + b) ^ 2 =
      4 * (x ^ 2 + b * x + c) - (4 * c - b ^ 2) := by ring
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  generalize 4 * c - b ^ 2 = D at *
  generalize x ^ 2 + b * x + c = q at *
  generalize ((i + 1 : ℕ) : ℝ) = m at *
  have hq0 := hq.ne'
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp
  linear_combination m * key

private lemma power_primitive {b c : ℝ} (hD : b ^ 2 < 4 * c) (j : ℕ) :
    ∃ F, RatLogArctan F ∧ ∀ x : ℝ,
      HasDerivAt F (1 / (x ^ 2 + b * x + c) ^ (j + 1)) x := by
  have hD0 : 0 < 4 * c - b ^ 2 := by linarith
  induction j with
  | zero =>
    set d := √(4 * c - b ^ 2) with hd
    have hd0 : 0 < d := Real.sqrt_pos.2 hD0
    have hd2 : d ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt hD0.le
    refine ⟨_, RatLogArctan.arctan (2 / d) (2 / d) (b / d), fun x => ?_⟩
    have h1 := ((((hasDerivAt_id x).const_mul (2 / d)).add_const
      (b / d)).arctan).const_mul (2 / d)
    simp only [id] at h1
    convert h1 using 1
    have hq : x ^ 2 + b * x + c ≠ 0 := by
      nlinarith [sq_nonneg (2 * x + b)]
    have hq2 : 1 + (2 / d * x + b / d) ^ 2 ≠ 0 := by positivity
    have h4 : 1 + (2 / d * x + b / d) ^ 2 =
        4 * (x ^ 2 + b * x + c) / d ^ 2 := by
      field_simp
      rw [hd2]
      ring
    rw [h4]
    field_simp
    ring
  | succ j ih =>
    obtain ⟨F, hF, hF'⟩ := ih
    set k : ℝ := (4 * ((j + 1 : ℕ) : ℝ) - 2) /
      (((j + 1 : ℕ) : ℝ) * (4 * c - b ^ 2)) with hk
    refine ⟨fun x => (2 * x + b) / (((j + 1 : ℕ) : ℝ) * (4 * c - b ^ 2) *
      (x ^ 2 + b * x + c) ^ (j + 1)) + k * F x, ?_, fun x => ?_⟩
    · refine RatLogArctan.add ?_ (hF.smul k)
      convert RatLogArctan.ratio (C 2 * X + C b)
        (C (((j + 1 : ℕ) : ℝ) * (4 * c - b ^ 2)) *
          (X ^ 2 + C b * X + C c) ^ (j + 1)) using 2 with x
      simp
    · have h1 := (lower_power hD (Nat.le_add_left 1 j) x).fun_add
        ((hF' x).const_mul k)
      convert h1 using 1
      rw [← hk]
      ring

private lemma fraction_primitive {q R : ℝ[X]} (hq : q.Monic)
    (hi : Irreducible q) (hR : R.degree < q.degree) (j : ℕ) :
    ∃ F, RatLogArctan F ∧ ∀ x, q.eval x ≠ 0 →
      HasDerivAt F (R.eval x / q.eval x ^ (j + 1)) x := by
  -- the logarithmic part: `q′ / q ^ (j + 1)`
  have hlog : ∃ F, RatLogArctan F ∧ ∀ x, q.eval x ≠ 0 →
      HasDerivAt F ((derivative q).eval x / q.eval x ^ (j + 1)) x := by
    rcases j with _ | j
    · refine ⟨_, RatLogArctan.log 1 q, fun x hx => ?_⟩
      have := (q.hasDerivAt x).log hx
      simpa [Real.log_abs] using this
    · refine ⟨_, RatLogArctan.ratio (C (-1 / ((j : ℝ) + 1))) (q ^ (j + 1)),
        fun x hx => ?_⟩
      simp only [eval_C, eval_pow]
      have h0 : (j : ℝ) + 1 ≠ 0 := by positivity
      have := (((q.hasDerivAt x).fun_pow (j + 1)).fun_inv
        (pow_ne_zero _ hx)).const_mul (-1 / ((j : ℝ) + 1))
      convert this using 1
      · ext y; rw [div_eq_mul_inv]
      · simp only [Nat.add_sub_cancel, pow_succ]
        push_cast
        field_simp
  rcases (real_factors hq).1 hi with ⟨a, rfl⟩ | ⟨b, c, hD, rfl⟩
  · rw [degree_X_sub_C] at hR
    obtain ⟨A, rfl⟩ : ∃ A : ℝ, R = C A :=
      ⟨_, eq_C_of_degree_le_zero (Order.lt_succ_iff.1 hR)⟩
    obtain ⟨F, hF, hF'⟩ := hlog
    refine ⟨_, hF.smul A, fun x hx => ?_⟩
    have := (hF' x hx).const_mul A
    convert this using 1
    simp
    ring
  · have hd : (X ^ 2 + C b * X + C c : ℝ[X]).degree = 2 := by
      compute_degree!
    rw [hd] at hR
    have hR' : R = C (R.coeff 1) * X + C (R.coeff 0) :=
      eq_X_add_C_of_degree_le_one (Order.lt_succ_iff.1 hR)
    obtain ⟨F, hF, hF'⟩ := hlog
    obtain ⟨G, hG, hG'⟩ := power_primitive hD j
    refine ⟨_, (hF.smul (R.coeff 1 / 2)).add
      (hG.smul (R.coeff 0 - R.coeff 1 * b / 2)), fun x hx => ?_⟩
    have := ((hF' x hx).const_mul (R.coeff 1 / 2)).fun_add
      ((hG' x).const_mul (R.coeff 0 - R.coeff 1 * b / 2))
    convert this using 1
    rw [hR']
    simp
    ring

/-- **Every rational function has a primitive in closed form**: a sum of a
rational function, logarithms and arctangents, valid wherever the denominator
is not zero. -/
theorem rational_primitive (P Q : ℝ[X]) (hQ : Q ≠ 0) :
    ∃ F, RatLogArctan F ∧
      ∀ x, Q.eval x ≠ 0 → HasDerivAt F (P.eval x / Q.eval x) x := by
  classical
  obtain ⟨s, n, hfac, hsn⟩ := real_factorization Q
  have hm : ∀ q ∈ s, q.Monic := fun q hq => (hsn q hq).1
  have hi : ∀ q ∈ s, Irreducible q := fun q hq =>
    (real_factors (hm q hq)).2 (hsn q hq).2.2
  have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ
  obtain ⟨S, r, hr, h⟩ := fractions_exist (s := s)
    (C Q.leadingCoeff⁻¹ * P) (q := fun q => q) hm hi
    (fun _ _ _ _ h => h) n
  obtain ⟨T, hT⟩ := poly_primitive S
  have hF : ∀ q : ℝ[X], ∀ j : Fin (n q), ∃ F, q ∈ s → RatLogArctan F ∧
      ∀ x, q.eval x ≠ 0 →
        HasDerivAt F ((r q j).eval x / q.eval x ^ (j.val + 1)) x := by
    intro q j
    by_cases hq : q ∈ s
    · obtain ⟨F, h1⟩ := fraction_primitive (hm q hq) (hi q hq) (hr q hq j) j
      exact ⟨F, fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose F hF using hF
  refine ⟨_, (RatLogArctan.ratio T 1).add (RatLogArctan.sum s
    (F := fun q x => ∑ j, F q j x) fun q hq => RatLogArctan.sum _
      fun j _ => (hF q j hq).1), fun x hx => ?_⟩
  have hx' : ∀ q ∈ s, q.eval x ≠ 0 := by
    rw [hfac, eval_mul, eval_prod] at hx
    intro q hq h0
    refine right_ne_zero_of_mul hx (Finset.prod_eq_zero hq ?_)
    rw [eval_pow, h0, zero_pow (hsn q hq).2.1]
  have h1 : P.eval x / Q.eval x = S.eval x + ∑ q ∈ s, ∑ j,
      (r q j).eval x / q.eval x ^ (j.val + 1) := by
    rw [← h x hx']
    conv_lhs => rw [hfac]
    simp only [eval_mul, eval_prod, eval_pow, eval_C]
    field_simp
  rw [h1]
  refine HasDerivAt.fun_add ?_ (HasDerivAt.fun_sum fun q hq =>
    HasDerivAt.fun_sum fun j _ => (hF q j hq).2 x (hx' q hq))
  have := T.hasDerivAt x
  rw [hT] at this
  simpa using this

/-- **The last step for `exp (-x²)`.** Liouville's theorem leaves only one
form for an elementary primitive of `exp (-x²)`: a rational function `P / Q`
times `exp (-x²)`. No rational function does it, not even on a short interval:
the points of any infinite set `s` are enough to exclude it. -/
theorem gauss_no_rational {P Q : ℝ[X]} {s : Set ℝ} (hs : s.Infinite) :
    ¬∀ x ∈ s, Q.eval x ≠ 0 ∧
      HasDerivAt (fun x => P.eval x / Q.eval x * exp (-x ^ 2))
        (exp (-x ^ 2)) x := by
  intro H
  obtain ⟨g, p, q, hP, hq, hco⟩ : ∃ g p q : ℝ[X], P = g * p ∧ Q = g * q ∧
      IsCoprime p q := by
    let _ := EuclideanDomain.gcdMonoid ℝ[X]
    obtain ⟨p, q, hp, hq, hu⟩ := extract_gcd P Q
    exact ⟨_, p, q, hp, hq, (gcd_isUnit_iff p q).1 hu⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hs.nonempty
    exact (H x hx).1 (by rw [hq, mul_zero, eval_zero])
  have hid : derivative p * q - p * derivative q - 2 * X * p * q -
      q ^ 2 = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hs.mono fun x hx => ?_)
    obtain ⟨h0, hD⟩ := H x hx
    have h1 : q.eval x ≠ 0 := by
      rw [hq, eval_mul] at h0; exact right_ne_zero_of_mul h0
    have he : (fun x => p.eval x / q.eval x * exp (-x ^ 2)) =ᶠ[𝓝 x]
        fun x => P.eval x / Q.eval x * exp (-x ^ 2) := by
      filter_upwards [Q.continuous.continuousAt.eventually_ne h0] with y hy
      rw [hq, eval_mul] at hy
      rw [hP, hq, eval_mul, eval_mul,
        mul_div_mul_left _ _ (left_ne_zero_of_mul hy)]
    have hu := (hD.congr_of_eventuallyEq he).unique
      (((p.hasDerivAt x).fun_div (q.hasDerivAt x) h1).fun_mul
        (hasDerivAt_pow 2 x).fun_neg.exp)
    have h2 : (eval x (derivative p) * eval x q -
        eval x p * eval x (derivative q)) / eval x q ^ 2 -
        2 * x * (eval x p / eval x q) = 1 := by
      refine mul_right_cancel₀ (Real.exp_pos (-x ^ 2)).ne' ?_
      push_cast at hu
      linear_combination -hu
    field_simp at h2
    simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_mul, eval_pow,
      eval_X, eval_ofNat]
    linear_combination h2
  have hdvd : q ∣ derivative q := hco.symm.dvd_of_dvd_mul_left
    ⟨derivative p - 2 * X * p - q, by linear_combination -hid⟩
  have hd0 : derivative q = 0 :=
    eq_zero_of_dvd_of_degree_lt hdvd (degree_derivative_lt hq0)
  have hlin : derivative p - q = C 2 * (X * p) := by
    refine mul_right_cancel₀ hq0 ?_
    rw [hd0] at hid
    rw [map_ofNat C 2]
    linear_combination hid
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hlin
    exact hq0 hlin
  have h3 := congrArg natDegree hlin
  rw [natDegree_C_mul two_ne_zero, natDegree_X_mul hp0] at h3
  have h4 := natDegree_sub_le (derivative p) q
  have h5 := natDegree_derivative_le p
  rw [derivative_eq_zero.1 hd0] at h4
  omega

end PartialFractions

private lemma contOn_inv {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, g x ≠ 0) : ContinuousOn (fun x => 1 / g x) s := by
  simp only [one_div]
  exact hg.inv₀ h

/-- **The hyperbolic distance** from the centre of the disc by partial
fractions: `2 / (1 - t²) = 1 / (1 - t) + 1 / (1 + t)`, so the integral from
`0` to `ρ < 1` is `ln ((1 + ρ) / (1 - ρ))`; for `ρ = 1 / 2` it is `ln 3`. -/
theorem hyperbolic_distance :
    (∀ t : ℝ, t ≠ 1 → t ≠ -1 →
      2 / (1 - t ^ 2) = 1 / (1 - t) + 1 / (1 + t)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∫ t in (0 : ℝ)..ρ, 2 / (1 - t ^ 2) =
      Real.log ((1 + ρ) / (1 - ρ))) ∧
    ∫ t in (0 : ℝ)..1 / 2, 2 / (1 - t ^ 2) = Real.log 3 ∧
    1.0986 < Real.log 3 ∧ Real.log 3 < 1.09865 := by
  have hfrac : ∀ t : ℝ, t ≠ 1 → t ≠ -1 →
      2 / (1 - t ^ 2) = 1 / (1 - t) + 1 / (1 + t) := by
    intro t h1 h2
    have h3 : 1 - t ≠ 0 := fun h => h1 (by linarith)
    have h4 : 1 + t ≠ 0 := fun h => h2 (by linarith)
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    field_simp
    ring
  have hint : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∫ t in (0 : ℝ)..ρ, 2 / (1 - t ^ 2) =
      Real.log ((1 + ρ) / (1 - ρ)) := by
    intro ρ h0 h1
    have hp : ∀ t ∈ uIcc 0 ρ, 1 + t ≠ 0 ∧ 1 - t ≠ 0 := by
      intro t ht
      rw [uIcc_of_le h0] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd : ∀ t ∈ uIcc 0 ρ, HasDerivAt
        (fun t => Real.log (1 + t) - Real.log (1 - t))
        (1 / (1 - t) + 1 / (1 + t)) t := by
      intro t ht
      have h2 := ((hasDerivAt_id' t).const_add 1).log (hp t ht).1
      have h3 := ((hasDerivAt_id' t).const_sub 1).log (hp t ht).2
      convert h2.fun_sub h3 using 1
      ring
    have hc : ContinuousOn (fun t : ℝ => 1 / (1 - t) + 1 / (1 + t))
        (uIcc 0 ρ) :=
      (contOn_inv (by fun_prop) fun t ht => (hp t ht).2).add
        (contOn_inv (by fun_prop) fun t ht => (hp t ht).1)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      hc.intervalIntegrable
    rw [add_zero, sub_zero, Real.log_one, sub_zero, sub_zero,
      ← Real.log_div (by linarith) (by linarith)] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h3 := hp t ht
    exact hfrac t (fun h => h3.2 (by rw [h, sub_self]))
      fun h => h3.1 (by rw [h]; norm_num)
  refine ⟨hfrac, hint, ?_, by linarith [Real.log_three_gt_d9],
    by linarith [Real.log_three_lt_d9]⟩
  rw [hint (1 / 2) (by norm_num) (by norm_num)]
  norm_num

/-- **The numerators by hand.** In
`1 / (x (x² + 1)) = A / x + (B x + D) / (x² + 1)` only `A = 1`, `B = -1`,
`D = 0` is possible, and these numbers do it. So `ln (|x| / √(x² + 1))` is a
primitive. -/
theorem numerators :
    (∀ A B D : ℝ, (∀ x : ℝ, x ≠ 0 →
      1 / (x * (x ^ 2 + 1)) = A / x + (B * x + D) / (x ^ 2 + 1)) ↔
        A = 1 ∧ B = -1 ∧ D = 0) ∧
    ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => Real.log (|x| / √(x ^ 2 + 1)))
      (1 / (x * (x ^ 2 + 1))) x := by
  refine ⟨fun A B D => ⟨fun h => ?_, ?_⟩, fun x hx => ?_⟩
  · have key : ∀ x : ℝ, x ≠ 0 →
        1 = A * (x ^ 2 + 1) + (B * x + D) * x := by
      intro x hx
      have h1 := h x hx
      have h2 : x ^ 2 + 1 ≠ 0 := by positivity
      field_simp at h1
      linarith
    have h1 := key 1 one_ne_zero
    have h2 := key (-1) (by norm_num)
    have h3 := key 2 two_ne_zero
    norm_num at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ x hx
    have h2 : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  · have h2 : 0 < x ^ 2 + 1 := by positivity
    have e : (fun x : ℝ => Real.log (|x| / √(x ^ 2 + 1))) =ᶠ[𝓝 x]
        fun x => Real.log x - Real.log (x ^ 2 + 1) / 2 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [Real.log_div (abs_ne_zero.2 hy) (by positivity), Real.log_abs,
        Real.log_sqrt (by positivity)]
    have h3 := (Real.hasDerivAt_log hx).fun_sub
      ((((hasDerivAt_pow 2 x).add_const 1).log h2.ne').div_const 2)
    refine (h3.congr_of_eventuallyEq e).congr_deriv ?_
    field_simp
    ring

/-! ### The substitution `t = tan (x / 2)` -/

/-- **The half-angle substitution.** With `t = tan (x / 2)`, which is the
slope of the line from `(-1, 0)` to `(cos x, sin x)`: the formulas for
`sin x`, `cos x` and `dt / dx`. -/
theorem half_angle {x : ℝ} (hx : cos (x / 2) ≠ 0) :
    let t := tan (x / 2)
    t = sin x / (1 + cos x) ∧ sin x = 2 * t / (1 + t ^ 2) ∧
      cos x = (1 - t ^ 2) / (1 + t ^ 2) ∧
      HasDerivAt (fun x => tan (x / 2)) ((1 + t ^ 2) / 2) x := by
  intro t
  have ht : t = sin (x / 2) / cos (x / 2) := Real.tan_eq_sin_div_cos _
  have h1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have h2 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (x / 2)
  have h4 : 1 + t ^ 2 = 1 / cos (x / 2) ^ 2 := by
    rw [ht]; field_simp; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht, h1, h2]
    field_simp
    ring
  · rw [h4, ht, h1]
    field_simp
  · rw [h4, ht, h2]
    field_simp
    linarith
  · rw [h4]
    have := (Real.hasDerivAt_tan hx).comp x ((hasDerivAt_id x).div_const 2)
    convert this using 1
    · rfl
    · ring

private lemma cont_inv {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, g x ≠ 0) : Continuous fun x => 1 / g x := by
  simp only [one_div]
  exact hg.inv₀ h

private lemma cos_pos_den {a b : ℝ} (h : |b| < a) (x : ℝ) :
    0 < a + b * cos x := by
  have h1 := Real.abs_cos_le_one x
  have h2 : |b * cos x| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) h1
  linarith [neg_abs_le (b * cos x)]

private lemma sq_pos_den {a b : ℝ} (h : |b| < a) : 0 < a ^ 2 - b ^ 2 := by
  have h1 := abs_lt.1 h
  nlinarith

/-- A primitive of `1 / (a + b cos x)`, `a > |b|`, without a jump: it is
valid on the whole line. -/
theorem cos_primitive {a b : ℝ} (h : |b| < a) (x : ℝ) :
    let s := √(a ^ 2 - b ^ 2)
    HasDerivAt (fun x => x / s - 2 / s *
      arctan (b * sin x / (a + s + b * cos x))) (1 / (a + b * cos x)) x := by
  intro s
  have hs : 0 < s := Real.sqrt_pos.2 (sq_pos_den h)
  have hs2 : s ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (sq_pos_den h).le
  have h1 := cos_pos_den h x
  have hv : 0 < a + s + b * cos x := by linarith
  have ha : 0 < a := (abs_nonneg b).trans_lt h
  have h2 := (((Real.hasDerivAt_sin x).const_mul b).fun_div
    (((Real.hasDerivAt_cos x).const_mul b).const_add (a + s)) hv.ne').arctan
  have h3 := ((hasDerivAt_id x).div_const s).fun_sub (h2.const_mul (2 / s))
  simp only [id] at h3
  convert h3 using 1
  have h4 := Real.sin_sq_add_cos_sq x
  have h5 : 1 + (b * sin x / (a + s + b * cos x)) ^ 2 =
      2 * (a + s) * (a + b * cos x) / (a + s + b * cos x) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hv.ne')]
    field_simp
    linear_combination b ^ 2 * h4 + hs2
  have h6 : b * cos x * (a + s + b * cos x) - b * sin x * (b * -sin x) =
      (a + s) * (a + b * cos x - s) := by
    linear_combination b ^ 2 * h4 + hs2
  rw [h5, h6]
  have := h1.ne'
  have := hv.ne'
  have : a + s ≠ 0 := by positivity
  field_simp
  ring

/-- **The integral of `1 / (a + b cos x)` over a full turn**, `a > |b|`. -/
theorem cos_integral {a b : ℝ} (h : |b| < a) :
    ∫ x in (0 : ℝ)..2 * π, 1 / (a + b * cos x) =
      2 * π / √(a ^ 2 - b ^ 2) := by
  have hc : Continuous fun x : ℝ => 1 / (a + b * cos x) :=
    cont_inv (by fun_prop) fun x => (cos_pos_den h x).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cos_primitive h x) (hc.intervalIntegrable _ _)]
  simp

/-- The example `a = 2`, `b = 1`: the value `2 π / √3 = 3.627599` and its
bounds from `1 ≤ 2 + cos x ≤ 3`. -/
theorem cos_example :
    ∫ x in (0 : ℝ)..2 * π, 1 / (2 + cos x) = 2 * π / √3 ∧
    3.6275985 < 2 * π / √3 ∧ 2 * π / √3 < 3.6275995 ∧
    2 * π / 3 < 2 * π / √3 ∧ 2 * π / √3 < 2 * π := by
  have h := cos_integral (a := 2) (b := 1) (by norm_num)
  rw [show (2 : ℝ) ^ 2 - 1 ^ 2 = 3 by norm_num] at h
  simp only [one_mul] at h
  have h3 : (0 : ℝ) < √3 := by positivity
  have h4 : (1.73205080 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : √3 < (1.73205081 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h6 := Real.pi_gt_d20
  have h7 := Real.pi_lt_d20
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h3]; nlinarith
  · rw [div_lt_iff₀ h3]; nlinarith
  · exact div_lt_div_of_pos_left (by positivity) h3 (by linarith)
  · rw [div_lt_iff₀ h3]; nlinarith

/-- Riemann's sum for `1 / (2 + cos x)` over a full turn with eight equal
steps is `97 π / 84 = 3.6278`; it differs from `2 π / √3` by less than
`0.0002`. -/
theorem cos_eight_steps :
    ∑ k ∈ Finset.range 8, 1 / (2 + cos (k * (π / 4))) * (π / 4) =
      97 * π / 84 ∧ (3.62775 < 97 * π / 84 ∧ 97 * π / 84 < 3.62785) ∧
    |97 * π / 84 - 2 * π / √3| < 0.0002 := by
  refine ⟨?_, ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩, ?_⟩
  · have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have h0 : 0 < √2 := by positivity
    have h1 : √2 < 2 := by nlinarith
    have c1 : cos (1 * (π / 4)) = √2 / 2 := by
      rw [one_mul, Real.cos_pi_div_four]
    have c2 : cos (2 * (π / 4)) = 0 := by
      rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
    have c3 : cos (3 * (π / 4)) = -(√2 / 2) := by
      rw [show 3 * (π / 4) = π - π / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    have c4 : cos (4 * (π / 4)) = -1 := by
      rw [show 4 * (π / 4) = π by ring, Real.cos_pi]
    have c5 : cos (5 * (π / 4)) = -(√2 / 2) := by
      rw [show 5 * (π / 4) = π / 4 + π by ring, Real.cos_add_pi,
        Real.cos_pi_div_four]
    have c6 : cos (6 * (π / 4)) = 0 := by
      rw [show 6 * (π / 4) = π / 2 + π by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have c7 : cos (7 * (π / 4)) = √2 / 2 := by
      rw [show 7 * (π / 4) = 2 * π - π / 4 by ring, Real.cos_two_pi_sub,
        Real.cos_pi_div_four]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    rw [c1, c2, c3, c4, c5, c6, c7, zero_mul, Real.cos_zero]
    have h3 : 2 + √2 / 2 ≠ 0 := by positivity
    have h4 : 2 + -(√2 / 2) ≠ 0 := by linarith
    have h5 : 1 / (2 + √2 / 2) + 1 / (2 + -(√2 / 2)) = 8 / 7 := by
      rw [div_add_div _ _ h3 h4, div_eq_div_iff (mul_ne_zero h3 h4)
        (by norm_num)]
      linear_combination 2 * h2
    linear_combination (π / 2) * h5
  · obtain ⟨-, h1, h2, -, -⟩ := cos_example
    have h3 := Real.pi_gt_d6
    have h4 := Real.pi_lt_d6
    rw [abs_lt]
    constructor <;> linarith

/-- **The trap.** `F x = 2 / √3 · arctan (tan (x / 2) / √3)` has the
derivative `1 / (2 + cos x)` wherever `t = tan (x / 2)` exists, and
`F 0 = F (2 π) = 0`; but at `x = π` it jumps from `π / √3` to `-π / √3`. The
jump is what the formula `F (2 π) - F 0` loses. -/
theorem half_angle_trap :
    let F : ℝ → ℝ := fun x => 2 / √3 * arctan (tan (x / 2) / √3)
    (∀ x, cos (x / 2) ≠ 0 → HasDerivAt F (1 / (2 + cos x)) x) ∧
    F 0 = 0 ∧ F (2 * π) = 0 ∧ Tendsto F (𝓝[<] π) (𝓝 (π / √3)) ∧
    Tendsto F (𝓝[>] π) (𝓝 (-(π / √3))) := by
  intro F
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨fun x hx => ?_, by simp [F], ?_, ?_, ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := half_angle hx
    have h4 := ((h2.div_const √3).arctan).const_mul (2 / √3)
    convert h4 using 1
    rw [h1]
    have h5 : 1 + tan (x / 2) ^ 2 ≠ 0 := by positivity
    have h6 : 1 + (tan (x / 2) / √3) ^ 2 =
        (3 + tan (x / 2) ^ 2) / 3 := by
      rw [div_pow, h33]; ring
    have h7 : 3 + tan (x / 2) ^ 2 ≠ 0 := by positivity
    rw [h6]
    have h8 : 2 + (1 - tan (x / 2) ^ 2) / (1 + tan (x / 2) ^ 2) =
        (3 + tan (x / 2) ^ 2) / (1 + tan (x / 2) ^ 2) := by
      field_simp; ring
    rw [h8]
    field_simp
    rw [h33]
  · simp only [F]
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_pi]
    simp
  · have h1 : Tendsto (fun x : ℝ => x / 2) (𝓝[<] π) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.div_const 2).tendsto π).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : x < π := hx
        show x / 2 < π / 2
        linarith
    have h2 := (Real.tendsto_tan_pi_div_two.comp h1).atTop_div_const h3
    have h4 := (Real.tendsto_arctan_atTop.mono_right
      nhdsWithin_le_nhds).comp h2
    have h5 := h4.const_mul (2 / √3)
    have h6 : 2 / √3 * (π / 2) = π / √3 := by field_simp
    rw [h6] at h5
    exact h5
  · have h1 : Tendsto (fun x : ℝ => x / 2 - π) (𝓝[>] π)
        (𝓝[>] (-(π / 2))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Continuous fun x : ℝ => x / 2 - π := by fun_prop
        have := (h0.tendsto π).mono_left
          (nhdsWithin_le_nhds (s := Ioi π))
        rwa [show π / 2 - π = -(π / 2) by ring] at this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : π < x := hx
        show -(π / 2) < x / 2 - π
        linarith
    have h2 := (Real.tendsto_tan_neg_pi_div_two.comp h1).atBot_div_const h3
    have h4 := (Real.tendsto_arctan_atBot.mono_right
      nhdsWithin_le_nhds).comp h2
    have h5 := h4.const_mul (2 / √3)
    have h6 : 2 / √3 * -(π / 2) = -(π / √3) := by field_simp
    rw [h6] at h5
    refine h5.congr fun x => ?_
    simp only [F, Function.comp, Real.tan_sub_pi]

/-- The same integral over half a turn, where `t` runs from `0` to `∞`. -/
theorem cos_half_turn :
    ∫ x in (0 : ℝ)..π, 1 / (2 + cos x) = π / √3 := by
  have hc : Continuous fun x : ℝ => 1 / (2 + cos x) :=
    cont_inv (by fun_prop) fun x => by
      have := Real.neg_one_le_cos x
      exact (by linarith : 0 < 2 + cos x).ne'
  have h1 : ∫ x in π..2 * π, 1 / (2 + cos x) =
      ∫ x in (0 : ℝ)..π, 1 / (2 + cos x) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => 1 / (2 + cos x)) (a := 0) (b := π) (2 * π)
    rw [show 2 * π - π = π by ring, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Real.cos_two_pi_sub]
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 π)
    (hc.intervalIntegrable π (2 * π))
  rw [h1, cos_example.1] at h2
  have h3 : 2 * π / √3 = π / √3 + π / √3 := by ring
  linarith

/-- The integral in the orbit of a planet: the full turn of
`1 / (1 + e cos φ) ^ 2`, `0 ≤ e < 1`. -/
theorem orbit_integral {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) :
    ∫ φ in (0 : ℝ)..2 * π, 1 / (1 + e * cos φ) ^ 2 =
      2 * π / ((1 - e ^ 2) * √(1 - e ^ 2)) := by
  have he : |e| < 1 := by rwa [abs_of_nonneg h0]
  have hp := fun x => cos_pos_den he x
  have hD : 0 < 1 - e ^ 2 := by simpa using sq_pos_den he
  have hc1 : Continuous fun x : ℝ => 1 / (1 + e * cos x) :=
    cont_inv (by fun_prop) fun x => (hp x).ne'
  have hc2 : Continuous fun x : ℝ => 1 / (1 + e * cos x) ^ 2 :=
    cont_inv (by fun_prop) fun x => pow_ne_zero 2 (hp x).ne'
  have hd : ∀ x, HasDerivAt (fun x => e * sin x / (1 + e * cos x))
      (1 / (1 + e * cos x) - (1 - e ^ 2) * (1 / (1 + e * cos x) ^ 2)) x := by
    intro x
    have := ((Real.hasDerivAt_sin x).const_mul e).fun_div
      (((Real.hasDerivAt_cos x).const_mul e).const_add 1) (hp x).ne'
    convert this using 1
    have h4 := Real.sin_sq_add_cos_sq x
    have := (hp x).ne'
    field_simp
    linear_combination -e ^ 2 * h4
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2 * π) (fun x _ => hd x)
    ((hc1.sub (hc2.const_mul (1 - e ^ 2))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    ((hc2.const_mul (1 - e ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, cos_integral he] at h2
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, zero_div, sub_zero,
    one_pow] at h2
  have h5 : 0 < √(1 - e ^ 2) := Real.sqrt_pos.2 hD
  have h6 := hD.ne'
  rw [eq_div_iff (by positivity)]
  have h7 : (1 - e ^ 2) *
      ∫ φ in (0 : ℝ)..2 * π, 1 / (1 + e * cos φ) ^ 2 =
        2 * π / √(1 - e ^ 2) := by linarith
  rw [mul_comm, mul_right_comm, h7]
  field_simp

/-! ## Improper integrals -/

private lemma cont_rpow_Ioi {s : Set ℝ} (r : ℝ) (h : ∀ x ∈ s, 0 < x) :
    ContinuousOn (fun x : ℝ => x ^ r) s := fun x hx =>
  (Real.continuousAt_rpow_const x r (Or.inl (h x hx).ne')).continuousWithinAt

private lemma power_piece {p u v : ℝ} (hp : p ≠ 1) (hu : 0 < u)
    (huv : u ≤ v) : ∫ x in u..v, x ^ (-p) =
      (v ^ (1 - p) - u ^ (1 - p)) / (1 - p) := by
  have h0 : (0 : ℝ) ∉ uIcc u v := by
    rw [uIcc_of_le huv]; exact fun h => absurd h.1 (not_le.2 hu)
  rw [integral_rpow (Or.inr ⟨fun h => hp (by linarith), h0⟩)]
  rw [show -p + 1 = 1 - p by ring]

private lemma inv_piece {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ x in u..v, x ^ (-1 : ℝ) = Real.log v - Real.log u := by
  have : ∫ x in u..v, x ^ (-1 : ℝ) = ∫ x in u..v, x⁻¹ := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Real.rpow_neg_one]
  rw [this, integral_inv_of_pos hu (hu.trans_le huv),
    Real.log_div (hu.trans_le huv).ne' hu.ne']

/-- **Powers on `[1, ∞)`.** The integral of `x ^ (-p)` has a value exactly
for `p > 1`, and then it is `1 / (p - 1)`. The computation behind it: over
`[1, R]` the integral is `(R ^ (1 - p) - 1) / (1 - p)`, and `ln R` for
`p = 1`. -/
theorem tail_power (p : ℝ) :
    (1 < p → HasFirstKind (fun x => x ^ (-p)) 1 (1 / (p - 1))) ∧
    (p ≤ 1 → ¬∃ I, HasFirstKind (fun x => x ^ (-p)) 1 I) ∧
    ∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, x ^ (-p) =
      if p = 1 then Real.log R else (R ^ (1 - p) - 1) / (1 - p) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ (-p)) (Ici 1) :=
    cont_rpow_Ioi _ fun x hx => one_pos.trans_le hx
  refine ⟨?_, ?_, fun R hR => ?_⟩
  · intro hp
    rw [first_kind_iff hc]
    have h1 : Tendsto (fun R : ℝ => (R ^ (-(p - 1)) - 1) / (1 - p)) atTop
        (𝓝 ((0 - 1) / (1 - p))) :=
      ((tendsto_rpow_neg_atTop (by linarith)).sub_const 1).div_const _
    have h2 : (0 - 1) / (1 - p) = 1 / (p - 1) := by
      rw [zero_sub, ← neg_sub p 1, neg_div_neg_eq]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [power_piece hp.ne' one_pos hR, Real.one_rpow, neg_sub]
  · rintro hp ⟨I, hI⟩
    rw [first_kind_iff hc] at hI
    refine not_tendsto_atTop_of_tendsto_nhds hI ?_
    rcases hp.lt_or_eq with hp | rfl
    · have h1 : Tendsto (fun R : ℝ => (R ^ (1 - p) - 1) / (1 - p)) atTop
          atTop := (tendsto_atTop_add_const_right _ (-1)
            (tendsto_rpow_atTop (by linarith))).atTop_div_const
              (by linarith)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with R hR
      rw [power_piece hp.ne one_pos hR, Real.one_rpow]
    · refine Real.tendsto_log_atTop.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with R hR
      rw [inv_piece one_pos hR, Real.log_one, sub_zero]
  · split_ifs with hp
    · rw [hp, inv_piece one_pos hR, Real.log_one, sub_zero]
    · rw [power_piece hp one_pos hR, Real.one_rpow]

/-- **Powers on `(0, 1]`.** The integral of `x ^ (-p)` has a value exactly
for `p < 1`, and then it is `1 / (1 - p)`. -/
theorem pole_power (p : ℝ) :
    (p < 1 → HasSecondKind (fun x => x ^ (-p)) 0 1 (1 / (1 - p))) ∧
    (1 ≤ p → ¬∃ I, HasSecondKind (fun x => x ^ (-p)) 0 1 I) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ (-p)) (Ioc 0 1) :=
    cont_rpow_Ioi _ fun x hx => hx.1
  constructor
  · intro hp
    rw [second_kind_iff one_pos hc]
    have h0 : Tendsto (fun c : ℝ => c ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 - p)
        (Or.inr (by linarith : 0 ≤ 1 - p))).tendsto
      rw [Real.zero_rpow (by linarith : 1 - p ≠ 0)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := (h0.const_sub 1).div_const (1 - p)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with c hc
    rw [power_piece hp.ne hc.1 hc.2, Real.one_rpow]
  · rintro hp ⟨I, hI⟩
    rw [second_kind_iff one_pos hc] at hI
    refine not_tendsto_atTop_of_tendsto_nhds hI ?_
    rcases hp.lt_or_eq with hp | rfl
    · have h0 : Tendsto (fun c : ℝ => c ^ (1 - p)) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (by linarith)
      have h1 : Tendsto (fun c : ℝ => (c ^ (1 - p) - 1) / (p - 1)) (𝓝[>] 0)
          atTop := (tendsto_atTop_add_const_right _ (-1) h0).atTop_div_const
            (by linarith)
      refine h1.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with c hc
      rw [power_piece hp.ne' hc.1 hc.2, Real.one_rpow,
        ← neg_div_neg_eq, neg_sub, neg_sub]
    · have h1 : Tendsto (fun c : ℝ => -Real.log c) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      refine h1.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with c hc
      rw [inv_piece hc.1 hc.2, Real.log_one, zero_sub]

/-- **The mirror between the two kinds.** For `p > 0` the mirror `y = x`
carries the region under `y = x ^ (-p)` over `(0, 1]` above the height `1`
to the region under `y = x ^ (-1 / p)` over `[1, ∞)`. For `0 < p < 1` the
two values differ by the unit square. -/
theorem mirror_kinds {p : ℝ} (hp : 0 < p) :
    Prod.swap '' {q : ℝ × ℝ | 0 < q.1 ∧ 1 ≤ q.2 ∧ q.2 ≤ q.1 ^ (-p)} =
      {q : ℝ × ℝ | 1 ≤ q.1 ∧ 0 < q.2 ∧ q.2 ≤ q.1 ^ (-(1 / p))} ∧
    (p < 1 → 1 / (1 - p) = 1 + 1 / (1 / p - 1)) := by
  constructor
  · ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨h0, h1, h2⟩, rfl, rfl⟩
      refine ⟨h1, h0, ?_⟩
      show a ≤ b ^ (-(1 / p))
      have h3 : 0 < b := one_pos.trans_le h1
      have h4 := Real.rpow_le_rpow_of_nonpos h3 h2
        (by rw [neg_nonpos]; positivity : -(1 / p) ≤ 0)
      rwa [← Real.rpow_mul h0.le, neg_mul_neg, mul_one_div_cancel hp.ne',
        Real.rpow_one] at h4
    · rintro ⟨h1, h0, h2⟩
      have h1 : 1 ≤ x := h1
      have h0 : 0 < y := h0
      have h2 : y ≤ x ^ (-(1 / p)) := h2
      refine ⟨y, x, ⟨h0, h1, ?_⟩, rfl, rfl⟩
      show x ≤ y ^ (-p)
      have h3 : 0 < x := one_pos.trans_le h1
      have h4 := Real.rpow_le_rpow_of_nonpos h0 h2 (by linarith : -p ≤ 0)
      rwa [← Real.rpow_mul h3.le, neg_mul_neg, one_div_mul_cancel hp.ne',
        Real.rpow_one] at h4
  · intro h1
    have h2 : 1 - p ≠ 0 := by linarith
    have h3 : 1 / p - 1 = (1 - p) / p := by field_simp
    rw [h3]
    field_simp
    ring

/-- **The five examples** of the list: the primitives of `x ^ 2` are
`x ^ 3 / 3 + C`; the area under `1 / x ^ 2` over `[1, 2]` and over `[1, ∞)`;
the area under `1 / √x` over `(0, 1]`; and the integral of `x ^ t` over
`[0, 1]` as a function of the parameter `t > -1`. The last four are the
panels of the figure. -/
theorem five_examples :
    (∀ G : ℝ → ℝ, IsPrimitive G (fun x => x ^ 2) univ ↔
      ∃ C, ∀ x, G x = x ^ 3 / 3 + C) ∧
    HasRiemann (fun x : ℝ => 1 / x ^ 2) 1 2 (1 / 2) ∧
    HasFirstKind (fun x : ℝ => 1 / x ^ 2) 1 1 ∧
    HasSecondKind (fun x : ℝ => 1 / √x) 0 1 2 ∧
    (∀ t : ℝ, -1 < t → ∫ x in (0 : ℝ)..1, x ^ t = 1 / (t + 1)) := by
  have e1 : ∀ x : ℝ, 1 / x ^ 2 = x ^ (-2 : ℝ) := fun x => by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, one_div]
    norm_cast
  have e2 : ∀ x : ℝ, 0 ≤ x → 1 / √x = x ^ (-(1 / 2) : ℝ) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx, one_div]
  have e3 : IsPrimitive (fun x => x ^ 3 / 3) (fun x => x ^ 2) univ := by
    intro x _
    refine (((hasDerivAt_pow 3 x).div_const 3).congr_deriv ?_
      ).hasDerivWithinAt
    norm_num
  refine ⟨fun G => (primitives_differ ordConnected_univ e3).trans
    (by simp only [mem_univ, true_implies]), ?_, ?_, ?_, fun t ht => ?_⟩
  · have hc : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Icc 1 2) := by
      simp only [e1]
      exact cont_rpow_Ioi _ fun x hx => one_pos.trans_le hx.1
    have h := riemann_continuous one_le_two hc
    have h2 : ∫ x in (1 : ℝ)..2, 1 / x ^ 2 = 1 / 2 := by
      simp only [e1]
      rw [power_piece (by norm_num) one_pos one_le_two]
      norm_num [Real.rpow_neg_one]
    rwa [h2] at h
  · have h := (tail_power 2).1 one_lt_two
    simp only [e1]
    norm_num at h ⊢
    exact h
  · have h := (pole_power (1 / 2)).1 (by norm_num)
    have hc : ContinuousOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
      cont_rpow_Ioi _ fun x hx => hx.1
    have hc' : ContinuousOn (fun x : ℝ => 1 / √x) (Ioc 0 1) :=
      hc.congr fun x hx => e2 x hx.1.le
    rw [second_kind_iff one_pos hc] at h
    rw [second_kind_iff one_pos hc']
    norm_num at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with c hc
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hc.2] at hx
    have := e2 x (hc.1.le.trans hx.1)
    norm_num at this
    simp only [this, one_div]
  · rw [integral_rpow (Or.inl ht), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero]

/-- `1 / √x` has no definite integral over `[0, 1]`, whatever its value at
`0`: it is not bounded. -/
theorem root_needs_limit {g : ℝ → ℝ} (hg : ∀ x ∈ Ioc 0 1, g x = 1 / √x) :
    ¬∃ I, HasRiemann g 0 1 I := by
  rintro ⟨I, hI⟩
  obtain ⟨M, hM⟩ := riemann_bounded one_pos hI
  set K := max M 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hx : 1 / (2 * K) ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; nlinarith⟩
  have h1 := hM _ ⟨hx.1.le, hx.2⟩
  rw [hg _ hx, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq (by positivity), one_div_one_div,
    abs_of_pos (by positivity)] at h1
  linarith [le_max_left M 1]

private lemma pieces {f : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hf : ContinuousOn f J) {a b c : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hc : c ∈ J) : (∫ x in a..b, f x) + ∫ x in b..c, f x =
      ∫ x in a..c, f x :=
  intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (hJ.uIcc_subset ha hb)).intervalIntegrable
    (hf.mono (hJ.uIcc_subset hb hc)).intervalIntegrable

/-- **Comparison.** If `0 ≤ f ≤ g` and the integral of `g` has the value `K`,
then the integral of `f` has a value, at most `K`; for both kinds. -/
theorem comparison {f g : ℝ → ℝ} {a b K : ℝ} :
    (ContinuousOn f (Ici a) → ContinuousOn g (Ici a) →
      (∀ x ≥ a, 0 ≤ f x ∧ f x ≤ g x) → HasFirstKind g a K →
      ∃ I ≤ K, HasFirstKind f a I) ∧
    (a < b → ContinuousOn f (Ioc a b) → ContinuousOn g (Ioc a b) →
      (∀ x ∈ Ioc a b, 0 ≤ f x ∧ f x ≤ g x) → HasSecondKind g a b K →
      ∃ I ≤ K, HasSecondKind f a b I) := by
  constructor
  · intro hf hg h hK
    have hK := (first_kind_iff hg).1 hK
    have hi : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Ici a) → ∀ u ≥ a, ∀ v ≥ a,
        IntervalIntegrable φ volume u v := fun hφ u hu v hv =>
      (hφ.mono (ordConnected_Ici.uIcc_subset hu hv)).intervalIntegrable
    have hmono : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Ici a) →
        (∀ x ≥ a, 0 ≤ φ x) →
        Monotone fun R => ∫ x in a..max a R, φ x := by
      intro φ hφ h0 R R' hR
      have h1 : max a R ≤ max a R' := max_le_max le_rfl hR
      have h2 := pieces ordConnected_Ici hφ (a := a) (b := max a R)
        (c := max a R') self_mem_Ici (mem_Ici.2 (le_max_left _ _))
        (mem_Ici.2 (le_max_left _ _))
      have h3 : 0 ≤ ∫ x in max a R..max a R', φ x :=
        intervalIntegral.integral_nonneg h1 fun x hx =>
          h0 x ((le_max_left _ _).trans hx.1)
      show ∫ x in a..max a R, φ x ≤ ∫ x in a..max a R', φ x
      linarith
    have hev : ∀ φ : ℝ → ℝ, (fun R => ∫ x in a..max a R, φ x) =ᶠ[atTop]
        fun R => ∫ x in a..R, φ x := fun φ => by
      filter_upwards [eventually_ge_atTop a] with R hR
      rw [max_eq_right hR]
    have hle : ∀ R, ∫ x in a..max a R, f x ≤ K := by
      intro R
      have h1 : ∫ x in a..max a R, f x ≤ ∫ x in a..max a R, g x :=
        intervalIntegral.integral_mono_on (le_max_left _ _)
          (hi hf a le_rfl _ (le_max_left _ _))
          (hi hg a le_rfl _ (le_max_left _ _)) fun x hx => (h x hx.1).2
      exact h1.trans ((hmono hg fun x hx => (h x hx).1.trans
        (h x hx).2).ge_of_tendsto (hK.congr' (hev g).symm) R)
    have hlim := tendsto_atTop_ciSup (hmono hf fun x hx => (h x hx).1)
      ⟨K, by rintro _ ⟨R, rfl⟩; exact hle R⟩
    exact ⟨_, ciSup_le hle, (first_kind_iff hf).2 (hlim.congr' (hev f))⟩
  · intro hab hf hg h hK
    have hK := (second_kind_iff hab hg).1 hK
    have hm : ∀ {c : ℝ}, a < c → min c b ∈ Ioc a b := fun hc =>
      ⟨lt_min hc hab, min_le_right _ _⟩
    have hbb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
    have hi : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Ioc a b) → ∀ u ∈ Ioc a b,
        ∀ v ∈ Ioc a b, IntervalIntegrable φ volume u v :=
      fun hφ u hu v hv =>
        (hφ.mono (ordConnected_Ioc.uIcc_subset hu hv)).intervalIntegrable
    have hanti : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Ioc a b) →
        (∀ x ∈ Ioc a b, 0 ≤ φ x) →
        AntitoneOn (fun c => ∫ x in min c b..b, φ x) (Ioi a) := by
      intro φ hφ h0 c hc c' hc' hcc
      have h1 : min c b ≤ min c' b := min_le_min hcc le_rfl
      have h2 := pieces ordConnected_Ioc hφ (hm hc) (hm hc') hbb
      have h3 : 0 ≤ ∫ x in min c b..min c' b, φ x :=
        intervalIntegral.integral_nonneg h1 fun x hx =>
          h0 x ⟨(hm hc).1.trans_le hx.1, hx.2.trans (min_le_right _ _)⟩
      show ∫ x in min c' b..b, φ x ≤ ∫ x in min c b..b, φ x
      linarith
    have hev : ∀ φ : ℝ → ℝ, (fun c => ∫ x in min c b..b, φ x) =ᶠ[𝓝[>] a]
        fun c => ∫ x in c..b, φ x := fun φ => by
      filter_upwards [Ioc_mem_nhdsGT hab] with c hc
      rw [min_eq_left hc.2]
    have hle : ∀ c ∈ Ioi a, ∫ x in min c b..b, f x ≤ K := by
      intro c hc
      have h1 : ∫ x in min c b..b, f x ≤ ∫ x in min c b..b, g x :=
        intervalIntegral.integral_mono_on (min_le_right _ _)
          (hi hf _ (hm hc) _ hbb) (hi hg _ (hm hc) _ hbb) fun x hx =>
            (h x ⟨(hm hc).1.trans_le hx.1, hx.2⟩).2
      refine h1.trans (ge_of_tendsto (hK.congr' (hev g).symm) ?_)
      filter_upwards [Ioo_mem_nhdsGT hc] with c' hc'
      exact hanti hg (fun x hx => (h x hx).1.trans (h x hx).2) hc'.1 hc
        hc'.2.le
    have hlim := (hanti hf fun x hx => (h x hx).1).tendsto_nhdsGT
      ⟨K, by rintro _ ⟨c, hc, rfl⟩; exact hle c hc⟩
    refine ⟨_, csSup_le (nonempty_Ioi.image _) ?_,
      (second_kind_iff hab hf).2 (hlim.congr' (hev f))⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hle c hc

private lemma cont_lin {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (α β : ℝ) :
    ContinuousOn (fun x => α * f x + β * g x) s := by
  fun_prop

/-- **The rules pass to the limit**: sums and constant factors of improper
integrals, for functions continuous on `[a, ∞)` and on `(a, b]`. -/
theorem improper_linear {f g : ℝ → ℝ} {a b I K : ℝ} (α β : ℝ) :
    (ContinuousOn f (Ici a) → ContinuousOn g (Ici a) →
      HasFirstKind f a I → HasFirstKind g a K →
      HasFirstKind (fun x => α * f x + β * g x) a (α * I + β * K)) ∧
    (a < b → ContinuousOn f (Ioc a b) → ContinuousOn g (Ioc a b) →
      HasSecondKind f a b I → HasSecondKind g a b K →
      HasSecondKind (fun x => α * f x + β * g x) a b (α * I + β * K)) := by
  constructor
  · intro hf hg hI hK
    rw [first_kind_iff hf] at hI
    rw [first_kind_iff hg] at hK
    rw [first_kind_iff (cont_lin hf hg α β)]
    refine ((hI.const_mul α).add (hK.const_mul β)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with R hR
    exact ((rules ordConnected_Ici hf hg self_mem_Ici (mem_Ici.2 hR)
      self_mem_Ici α β).1).symm
  · intro hab hf hg hI hK
    have hb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
    rw [second_kind_iff hab hf] at hI
    rw [second_kind_iff hab hg] at hK
    rw [second_kind_iff hab (cont_lin hf hg α β)]
    refine ((hI.const_mul α).add (hK.const_mul β)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hab] with c hc
    exact ((rules ordConnected_Ioc hf hg hc hb hb α β).1).symm

private lemma abs_shift (y : ℝ) : 0 ≤ 1 * y + 1 * |y| ∧
    1 * y + 1 * |y| ≤ 2 * |y| + 0 * |y| := by
  constructor <;> linarith [neg_abs_le y, le_abs_self y]

/-- **Absolute convergence.** If the integral of `|f|` has the value `K`, then
the integral of `f` has a value `I`, and `|I| ≤ K`; for both kinds. -/
theorem absolute_convergence {f : ℝ → ℝ} {a b K : ℝ} :
    (ContinuousOn f (Ici a) → HasFirstKind (fun x => |f x|) a K →
      ∃ I, |I| ≤ K ∧ HasFirstKind f a I) ∧
    (a < b → ContinuousOn f (Ioc a b) →
      HasSecondKind (fun x => |f x|) a b K →
      ∃ I, |I| ≤ K ∧ HasSecondKind f a b I) := by
  constructor
  · intro hf hK
    have hg : ContinuousOn (fun x => |f x|) (Ici a) := hf.abs
    have h2 := (improper_linear (b := a) 2 0).1 hg hg hK hK
    obtain ⟨I, -, hI⟩ := (comparison (b := a)
      (f := fun x => 1 * f x + 1 * |f x|)).1
      (cont_lin hf hg 1 1) (cont_lin hg hg 2 0)
      (fun x _ => abs_shift (f x)) h2
    have h3 := (improper_linear (b := a) 1 (-1)).1 (cont_lin hf hg 1 1) hg
      hI hK
    have h4 : HasFirstKind f a (1 * I + -1 * K) := by
      convert h3 using 2 with x
      ring
    refine ⟨_, ?_, h4⟩
    have h5 := (first_kind_iff hf).1 h4
    refine le_of_tendsto_of_tendsto h5.abs ((first_kind_iff hg).1 hK) ?_
    filter_upwards [eventually_ge_atTop a] with R hR
    exact intervalIntegral.abs_integral_le_integral_abs hR
  · intro hab hf hK
    have hg : ContinuousOn (fun x => |f x|) (Ioc a b) := hf.abs
    have h2 := (improper_linear 2 0).2 hab hg hg hK hK
    obtain ⟨I, -, hI⟩ := (comparison
      (f := fun x => 1 * f x + 1 * |f x|)).2 hab
      (cont_lin hf hg 1 1) (cont_lin hg hg 2 0)
      (fun x _ => abs_shift (f x)) h2
    have h3 := (improper_linear 1 (-1)).2 hab (cont_lin hf hg 1 1) hg hI hK
    have h4 : HasSecondKind f a b (1 * I + -1 * K) := by
      convert h3 using 2 with x
      ring
    refine ⟨_, ?_, h4⟩
    have h5 := (second_kind_iff hab hf).1 h4
    refine le_of_tendsto_of_tendsto h5.abs
      ((second_kind_iff hab hg).1 hK) ?_
    filter_upwards [Ioc_mem_nhdsGT hab] with c hc
    exact intervalIntegral.abs_integral_le_integral_abs hc.2

/-- The exponential tail: the integral of `exp (-s x)` over `[0, ∞)` is
`1 / s` for `s > 0`. -/
theorem exp_tail {s : ℝ} (hs : 0 < s) :
    HasFirstKind (fun x => exp (-(s * x))) 0 (1 / s) := by
  rw [first_kind_iff (by fun_prop)]
  have h1 : Tendsto (fun R : ℝ => (1 - exp (-(s * R))) / s) atTop
      (𝓝 ((1 - 0) / s)) := by
    refine Tendsto.div_const (Tendsto.const_sub 1 ?_) s
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hs)
  rw [sub_zero] at h1
  refine h1.congr fun R => ?_
  have hd : ∀ x ∈ uIcc 0 R, HasDerivAt (fun x => -exp (-(s * x)) / s)
      (exp (-(s * x))) x := by
    intro x _
    have := (((((hasDerivAt_id x).const_mul s).fun_neg).exp).fun_neg
      ).div_const s
    simp only [id] at this
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- `exp (-x²)` has an integral over `[0, ∞)`: compare it with
`exp (1 - 2 x)`, because `x² ≥ 2 x - 1`. The value is at most `e / 2`, and at
least `2 / 3`, because the function is at least `1 - x²`. -/
theorem gauss_converges : ∃ I, 2 / 3 ≤ I ∧ I ≤ exp 1 / 2 ∧
    HasFirstKind (fun x => exp (-x ^ 2)) 0 I := by
  have h := (improper_linear (b := 0) (exp 1) 0).1 (by fun_prop) (by fun_prop)
    (exp_tail two_pos) (exp_tail two_pos)
  have hle : ∀ x : ℝ, exp (-x ^ 2) ≤
      exp 1 * exp (-(2 * x)) + 0 * exp (-(2 * x)) := by
    intro x
    rw [zero_mul, add_zero, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - 1)])
  obtain ⟨I, hI, h1⟩ := (comparison (f := fun x => exp (-x ^ 2))
    (b := 0)).1 (by fun_prop) (by fun_prop)
    (fun x _ => ⟨(Real.exp_pos _).le, hle x⟩) h
  refine ⟨I, ?_, hI.trans_eq (by ring), h1⟩
  have hc : Continuous fun x : ℝ => exp (-x ^ 2) := by fun_prop
  refine ge_of_tendsto ((first_kind_iff hc.continuousOn).1 h1) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h2 : ∫ x in (0 : ℝ)..1, (1 - x ^ 2) = 2 / 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  have h3 : ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, exp (-x ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hc.intervalIntegrable _ _) fun x _ => by
        linarith [Real.add_one_le_exp (-x ^ 2)]
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable 1 R)
  have h5 : 0 ≤ ∫ x in (1 : ℝ)..R, exp (-x ^ 2) :=
    intervalIntegral.integral_nonneg hR fun x _ => (Real.exp_pos _).le
  linarith

/-- The exact value of the last integral is `√π / 2 = 0.8862…`, a theorem of
Mathlib. -/
theorem gauss_value : HasFirstKind (fun x => exp (-x ^ 2)) 0 (√π / 2) ∧
    0.8862 < √π / 2 ∧ √π / 2 < 0.88625 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [first_kind_iff (by fun_prop)]
    have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq one_pos).integrableOn tendsto_id
    rw [integral_gaussian_Ioi, div_one] at h
    simpa using h
  · have : (1.7724 : ℝ) < √π := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [Real.pi_gt_d6]
    linarith
  · have : √π < (1.7725 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d6]
    linarith

/-- **Do not split into divergent parts.** The integral of
`1 / (x (x² + 1)) = 1 / x - x / (x² + 1)` over `[1, ∞)` is
`ln 2 / 2 = 0.3466`, but neither summand has an integral there. For `x ≥ 1`
the function lies between `1 / (2 x³)` and `1 / x³`, and the integral of
`1 / x³` is `1 / 2`. -/
theorem split_diverges :
    HasFirstKind (fun x => 1 / (x * (x ^ 2 + 1))) 1 (Real.log 2 / 2) ∧
    (¬∃ I, HasFirstKind (fun x => 1 / x) 1 I) ∧
    (¬∃ I, HasFirstKind (fun x => x / (x ^ 2 + 1)) 1 I) ∧
    (∀ x : ℝ, 1 ≤ x → 1 / 2 * (1 / x ^ 3) ≤ 1 / (x * (x ^ 2 + 1)) ∧
      1 / (x * (x ^ 2 + 1)) ≤ 1 / x ^ 3) ∧
    HasFirstKind (fun x => 1 / x ^ 3) 1 (1 / 2) ∧
    0.34655 < Real.log 2 / 2 ∧ Real.log 2 / 2 < 0.3466 := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + 1 := fun x => by positivity
  have hne : ∀ x ∈ Ici (1 : ℝ), x ≠ 0 := fun x hx =>
    (one_pos.trans_le hx).ne'
  have hc : ContinuousOn (fun x : ℝ => 1 / (x * (x ^ 2 + 1))) (Ici 1) :=
    contOn_inv (by fun_prop) fun x hx => mul_ne_zero (hne x hx) (hpos x).ne'
  have hc2 : ContinuousOn (fun x : ℝ => x / (x ^ 2 + 1)) (Ici 1) :=
    (continuous_id.div (by fun_prop) fun x => (hpos x).ne').continuousOn
  have h1 : HasFirstKind (fun x => 1 / (x * (x ^ 2 + 1))) 1
      (Real.log 2 / 2) := by
    rw [first_kind_iff hc]
    have hl : Tendsto (fun R : ℝ => Real.log ((√(1 + R⁻¹ ^ 2))⁻¹)) atTop
        (𝓝 (Real.log ((√(1 + (0 : ℝ) ^ 2))⁻¹))) :=
      (((tendsto_inv_atTop_zero.pow 2).const_add 1).sqrt.inv₀
        (by norm_num)).log (by norm_num)
    have h2 : Real.log ((√(1 + (0 : ℝ) ^ 2))⁻¹) + Real.log 2 / 2 =
        Real.log 2 / 2 := by norm_num
    rw [← h2]
    refine (hl.add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    have hs : uIcc 1 R ⊆ Ici 1 := by
      rw [uIcc_of_le hR]; exact Icc_subset_Ici_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => numerators.2 x (hne x (hs hx)))
      (hc.mono hs).intervalIntegrable]
    have h3 : |R| / √(R ^ 2 + 1) = (√(1 + R⁻¹ ^ 2))⁻¹ := by
      have h4 : 1 + R⁻¹ ^ 2 = (R ^ 2 + 1) / R ^ 2 := by field_simp
      rw [h4, Real.sqrt_div (hpos R).le, Real.sqrt_sq hR0.le, inv_div,
        abs_of_pos hR0]
    have h5 : Real.log (|(1 : ℝ)| / √(1 ^ 2 + 1)) = -(Real.log 2 / 2) := by
      norm_num [Real.log_sqrt]
    rw [h3, h5, sub_neg_eq_add]
  have h2 : ¬∃ I, HasFirstKind (fun x => 1 / x) 1 I := by
    have h := (tail_power 1).2.1 le_rfl
    simp only [Real.rpow_neg_one] at h
    simpa only [one_div] using h
  refine ⟨h1, h2, ?_, fun x hx => ?_, ?_, by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_two_lt_d9]⟩
  · rintro ⟨J, hJ⟩
    refine h2 ⟨1 * (Real.log 2 / 2) + 1 * J, ?_⟩
    have h := (improper_linear (b := 1) 1 1).1 hc hc2 h1 hJ
    obtain ⟨K, hK, hKl⟩ := h
    refine ⟨K, fun R hR => ?_, hKl⟩
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hK R hR ε hε
    refine ⟨δ, hδ, fun n x ξ hcut hsm => ?_⟩
    have e : riemannSum (fun x => 1 / x) n x ξ = riemannSum (fun x =>
        1 * (1 / (x * (x ^ 2 + 1))) + 1 * (x / (x ^ 2 + 1))) n x ξ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hx1 : (1 : ℝ) ≤ ξ k := by
        have := (cut_mem hcut k (Finset.mem_range.1 hk).le).1
        exact this.trans (hcut.inside k (Finset.mem_range.1 hk)).1
      have h0 : ξ k ≠ 0 := hne _ hx1
      have h3 := (hpos (ξ k)).ne'
      congr 1
      field_simp
      ring
    rw [e]
    exact H n x ξ hcut hsm
  · have hx0 : 0 < x := one_pos.trans_le hx
    constructor
    · rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [mul_nonneg (mul_nonneg hx0.le (sub_nonneg.2 hx))
        (by linarith : 0 ≤ x + 1)]
    · refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
  · have h := (tail_power 3).1 (by norm_num)
    have e1 : ∀ x : ℝ, 1 / x ^ 3 = x ^ (-3 : ℝ) := fun x => by
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, one_div]
      norm_cast
    simp only [e1]
    norm_num at h ⊢
    exact h

/-- **`sin x / x` converges** on `[0, ∞)` (with the value `1` at `0`):
integration by parts leaves the integral of `cos x / x ^ 2`, which converges
absolutely. -/
theorem sine_over_x :
    (∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, sin x / x =
      cos 1 - cos R / R - ∫ x in (1 : ℝ)..R, cos x / x ^ 2) ∧
    (∃ K, HasFirstKind (fun x => |cos x / x ^ 2|) 1 K) ∧
    ∃ I, HasFirstKind Real.sinc 0 I := by
  have hparts : ∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, sin x / x =
      cos 1 - cos R / R - ∫ x in (1 : ℝ)..R, cos x / x ^ 2 := by
    intro R hR
    have hx : ∀ x ∈ Icc 1 R, x ≠ 0 := fun x hx =>
      (one_pos.trans_le hx.1).ne'
    have hc1 : ContinuousOn (fun x : ℝ => 1 / x) (Icc 1 R) := by
      simp only [one_div]
      exact continuousOn_inv₀.mono hx
    have hc2 : ContinuousOn (fun x : ℝ => -(1 / x ^ 2)) (Icc 1 R) :=
      (cont_inv_sq hx).neg
    have h1 : ∫ x in (1 : ℝ)..R, sin x / x =
        ∫ x in (1 : ℝ)..R, (1 / x) * sin x :=
      intervalIntegral.integral_congr fun x _ => by ring
    have h2 := by_parts (u := fun x : ℝ => 1 / x) (v := fun x => -cos x)
      (u' := fun x => -(1 / x ^ 2)) (v' := sin) hR hc1 (by fun_prop)
      (fun x h => by
        have := hasDerivAt_inv (hx x (Ioo_subset_Icc_self h))
        convert this using 1
        · ext y; rw [one_div]
        · rw [one_div])
      (fun x _ => by simpa using (Real.hasDerivAt_cos x).fun_neg)
      hc2 (by fun_prop)
    have h3 : ∫ x in (1 : ℝ)..R, -(1 / x ^ 2) * -cos x =
        ∫ x in (1 : ℝ)..R, cos x / x ^ 2 :=
      intervalIntegral.integral_congr fun x _ => by ring
    rw [h1, h2, h3]
    ring
  have hinv : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Ici 1) :=
    cont_inv_sq fun x hx => (one_pos.trans_le hx).ne'
  have hc : ContinuousOn (fun x : ℝ => cos x / x ^ 2) (Ici 1) :=
    (Real.continuous_cos.continuousOn.mul hinv).congr fun x _ =>
      (mul_one_div (cos x) (x ^ 2)).symm
  obtain ⟨K, -, hK⟩ := (comparison (b := 1)).1 hc.abs hinv
    (fun x _ => ⟨abs_nonneg _, by
      rw [div_eq_mul_one_div, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / x ^ 2)]
      exact mul_le_of_le_one_left (by positivity)
        (Real.abs_cos_le_one x)⟩) five_examples.2.2.1
  obtain ⟨I, -, hI⟩ := (absolute_convergence (b := 1)).1 hc hK
  rw [first_kind_iff hc] at hI
  refine ⟨hparts, ⟨K, hK⟩,
    (∫ x in (0 : ℝ)..1, Real.sinc x) + (cos 1 - 0 - I), ?_⟩
  rw [first_kind_iff Real.continuous_sinc.continuousOn]
  have h0 : Tendsto (fun R : ℝ => cos R / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => R⁻¹) ?_
      tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one R)
  refine (((h0.const_sub (cos 1)).sub hI).const_add _).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h5 := intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 1)
    (Real.continuous_sinc.intervalIntegrable 1 R)
  rw [← h5, ← hparts R hR]
  congr 1
  refine intervalIntegral.integral_congr fun x h => ?_
  rw [uIcc_of_le hR] at h
  exact (Real.sinc_of_ne_zero (one_pos.trans_le h.1).ne').symm

private lemma arch (k : ℕ) :
    ∫ x in (k * π)..((k + 1 : ℕ) * π), |sin x| = 2 := by
  have h := intervalIntegral.integral_comp_add_right
    (fun x => |sin x|) (a := 0) (b := π) (k * π)
  rw [zero_add, show π + k * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring]
    at h
  rw [← h]
  have : ∀ x ∈ uIcc 0 π, |sin (x + k * π)| = sin x := by
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)]
  rw [intervalIntegral.integral_congr this, integral_sin]
  norm_num

/-- **It does not converge absolutely**: the arch of `|sin x| / x` over
`[k π, (k + 1) π]` has at least the area `2 / ((k + 1) π)`, and the sum of
these numbers has no bound, because `1 + 1 / 2 + … + 1 / n` is at least the
integral `ln (n + 1)` of `1 / x` over `[1, n + 1]`. -/
theorem sine_over_x_not_absolute :
    (∀ k : ℕ, 2 / ((k + 1) * π) ≤
      ∫ x in (k * π)..((k + 1 : ℕ) * π), |Real.sinc x|) ∧
    (∀ n : ℕ, Real.log (n + 1) ≤
      ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) ∧
    ¬∃ I, HasFirstKind (fun x => |Real.sinc x|) 0 I := by
  have hc : Continuous fun x => |Real.sinc x| := Real.continuous_sinc.abs
  have h : ∀ k : ℕ, 2 / ((k + 1) * π) ≤
      ∫ x in (k * π)..((k + 1 : ℕ) * π), |Real.sinc x| := by
    intro k
    have hπ := Real.pi_pos
    have hk : (0 : ℝ) < (k + 1) * π := by positivity
    have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by
      push_cast; nlinarith
    rw [div_eq_inv_mul, ← arch k, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hc.intervalIntegrable _ _) fun x hx => ?_
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    · have hx0 : 0 < x := lt_of_le_of_ne
        ((by positivity : (0 : ℝ) ≤ k * π).trans hx.1) h0.symm
      rw [Real.sinc_of_ne_zero h0, abs_div, abs_of_pos hx0, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine inv_anti₀ hx0 (hx.2.trans_eq ?_)
      push_cast
      ring
  refine ⟨h, fun n => ?_, ?_⟩
  · have := log_add_one_le_harmonic n
    push_cast [harmonic] at this
    simpa only [one_div] using this
  rintro ⟨I, hI⟩
  rw [first_kind_iff hc.continuousOn] at hI
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * π) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
  have h2 := hI.comp h1
  refine not_tendsto_atTop_of_tendsto_nhds h2 ?_
  have h3 : Tendsto (fun n : ℕ => 2 / π *
      ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono (fun n => ?_) h3
  rw [Function.comp, Finset.mul_sum]
  have h4 := intervalIntegral.sum_integral_adjacent_intervals (n := n)
    (a := fun k : ℕ => (k : ℝ) * π) (f := fun x => |Real.sinc x|)
    (μ := volume) fun k _ => hc.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul] at h4
  rw [← h4]
  refine Finset.sum_le_sum fun k _ => (le_of_eq ?_).trans (h k)
  field_simp

/-- Both ends must be taken separately: the integral of `x` over `[-R, R]` is
`0` for every `R`, but the integral over `[0, ∞)` has no value. -/
theorem two_ends : (∀ R : ℝ, ∫ x in (-R)..R, x = 0) ∧
    ¬∃ I, HasFirstKind (fun x => x) 0 I := by
  refine ⟨fun R => by rw [integral_id]; ring, ?_⟩
  rintro ⟨I, hI⟩
  rw [first_kind_iff (by fun_prop)] at hI
  refine not_tendsto_atTop_of_tendsto_nhds hI ?_
  have : Tendsto (fun R : ℝ => R ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  refine this.congr fun R => ?_
  rw [integral_id]
  ring

/-- **The work of escape**: the integral of the force `k / r ^ 2` from the
distance `R` to infinity is `k / R`. It is the force at the distance `R`
times the way `R`. -/
theorem escape_work {R : ℝ} (hR : 0 < R) (k : ℝ) :
    HasFirstKind (fun r => k / r ^ 2) R (k / R) ∧
    k / R = k / R ^ 2 * R := by
  refine ⟨?_, by field_simp⟩
  have hc : ContinuousOn (fun r : ℝ => k / r ^ 2) (Ici R) := by
    have h := (continuousOn_const (c := k)).mul (cont_inv_sq (s := Ici R)
      fun x hx => (hR.trans_le hx).ne')
    refine h.congr fun x _ => ?_
    show k / x ^ 2 = k * (1 / x ^ 2)
    ring
  rw [first_kind_iff hc]
  have h1 : Tendsto (fun S : ℝ => k / R - k * S⁻¹) atTop
      (𝓝 (k / R - k * 0)) := (tendsto_inv_atTop_zero.const_mul k).const_sub _
  rw [mul_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop R] with S hS
  have hd : ∀ x ∈ uIcc R S,
      HasDerivAt (fun x => -(k * x⁻¹)) (k / x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hS] at hx
    have := ((hasDerivAt_inv (hR.trans_le hx.1).ne').const_mul k).fun_neg
    convert this using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.mono (by rw [uIcc_of_le hS]; exact Icc_subset_Ici_self)
      ).intervalIntegrable]
  ring

/-- The numbers of the escape from the Earth, `G M = 3.986004 · 10¹⁴` and
`R = 6.371 · 10⁶` in metres and seconds: `6.2565 · 10⁷` joules for each
kilogram, and the speed `v` with `v² / 2` equal to it is `11.19` km/s. The
force on a kilogram at the surface is `9.82` newtons. -/
theorem escape_numbers {W v : ℝ} (hW : W = 3.986004e14 / 6.371e6)
    (hv : 0 < v) (h : v ^ 2 / 2 = W) :
    6.25645e7 < W ∧ W < 6.25655e7 ∧ 11185 < v ∧ v < 11187 ∧
    (9.815 : ℝ) < 3.986004e14 / 6.371e6 ^ 2 ∧
    (3.986004e14 / 6.371e6 ^ 2 : ℝ) < 9.825 := by
  have h1 : 6.25648e7 < W ∧ W < 6.25649e7 := by
    rw [hW]; constructor <;> norm_num
  refine ⟨by linarith [h1.1], by linarith [h1.2], ?_, ?_, by norm_num,
    by norm_num⟩
  · by_contra hc
    have := not_lt.1 hc
    nlinarith [h1.1]
  · by_contra hc
    have := not_lt.1 hc
    nlinarith [h1.2]

/-! ### Integrals with a parameter -/

/-- **An integral with a parameter** is a function of the parameter; if
`f (x, t)` is continuous on the rectangle `[a, b] × [c, d]`, the function
`F t = ∫ f (x, t) dx` is continuous on `[c, d]`. -/
theorem parameter_continuous {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2)
      (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun t => ∫ x in a..b, f x t) (Icc c d) := by
  rcases lt_or_ge d c with hcd | hcd
  · rw [Icc_eq_empty (not_le.2 hcd)]
    exact continuousOn_empty _
  · let g : ℝ → ℝ → ℝ := fun t x =>
      f (projIcc a b hab x) (projIcc c d hcd t)
    have hg : Continuous (Function.uncurry g) := by
      have h1 : Continuous fun q : ℝ × ℝ =>
          (((projIcc a b hab q.2 : ℝ), (projIcc c d hcd q.1 : ℝ)) :
            ℝ × ℝ) := by fun_prop
      exact hf.comp_continuous h1 fun q => ⟨(projIcc a b hab q.2).2,
        (projIcc c d hcd q.1).2⟩
    have h2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hg a b
    refine h2.continuousOn.congr fun t ht => ?_
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    show f x t = f (projIcc a b hab x) (projIcc c d hcd t)
    rw [projIcc_of_mem hab hx, projIcc_of_mem hcd ht]

/-- On an infinite interval the continuity may be lost: the integral of
`t exp (-t x)` over `[0, ∞)` is `1` for every `t > 0` and `0` for `t = 0`. -/
theorem parameter_jump :
    (∀ t : ℝ, 0 < t → HasFirstKind (fun x => t * exp (-(t * x))) 0 1) ∧
    HasFirstKind (fun x => 0 * exp (-(0 * x))) 0 0 := by
  constructor
  · intro t ht
    have h := (improper_linear (b := 0) t 0).1 (by fun_prop) (by fun_prop)
      (exp_tail ht) (exp_tail ht)
    have e : t * (1 / t) + 0 * (1 / t) = 1 := by field_simp; ring
    rw [e] at h
    convert h using 2 with x
    ring
  · rw [first_kind_iff (by fun_prop)]
    simp

/-! ## What an integral measures -/

/-- **Length.** The lengths of the polygons inscribed in a curve `γ` with a
continuous velocity `γ′` have the least upper bound `∫ ‖γ′ t‖ dt`: the length
is the integral of the speed. -/
theorem curve_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) :
    IsLUB {L | ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = a ∧ x n = b ∧
      (∀ k < n, x k ≤ x (k + 1)) ∧
      L = ∑ k ∈ Finset.range n, ‖γ (x (k + 1)) - γ (x k)‖}
      (∫ t in a..b, ‖γ' t‖) := by
  have hftc : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      γ v - γ u = ∫ t in u..v, γ' t := by
    intro u v hu huv hv
    have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (hγ.mono hs) (fun t ht => hd t ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩)
      ?_).symm
    exact (hγ'.mono (by rwa [uIcc_of_le huv])).intervalIntegrable
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable γ' volume u v := fun u v hu huv hv =>
    (hγ'.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)
      ).intervalIntegrable
  constructor
  · rintro L ⟨n, x, h0, hn, hx, rfl⟩
    have hc : IsCut a b n x x := ⟨h0, hn, fun k hk => ⟨le_rfl, hx k hk⟩⟩
    have hm := cut_mem hc
    have h1 : ∫ t in a..b, ‖γ' t‖ =
        ∑ k ∈ Finset.range n, ∫ t in x k..x (k + 1), ‖γ' t‖ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
        (hint _ _ (hm k hk.le).1 (hx k hk) (hm (k + 1) hk).2).norm, h0, hn]
    rw [h1]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [hftc _ _ (hm k hk.le).1 (hx k hk) (hm (k + 1) hk).2]
    exact intervalIntegral.norm_integral_le_integral_norm (hx k hk)
  · intro M hM
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hη : 0 < ε / 2 / (b - a + 1) := by
      have : 0 < b - a + 1 := by linarith
      positivity
    obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hγ') _ hη
    obtain ⟨δ₂, hδ₂, H₂⟩ := riemann_continuous hab hγ'.norm (ε / 2)
      (by positivity)
    obtain ⟨n, hn, hs⟩ := exists_fine a b (lt_min hδ₁ hδ₂)
    set x := even a b n with hx
    have hstep : ∀ k, x k ≤ x (k + 1) := even_le hab n
    have hc : IsCut a b n x x := even_cut hn fun k _ => ⟨le_rfl, hstep k⟩
    have hm := cut_mem hc
    have hw : ∀ k, x (k + 1) - x k = (b - a) / n := even_step a b n
    have h1 := H₂ n x x hc fun k _ => by
      rw [hw]; exact hs.trans_le (min_le_right _ _)
    have h2 := hM ⟨n, x, hc.first, hc.last, fun k _ => hstep k, rfl⟩
    have h3 : riemannSum (fun t => ‖γ' t‖) n x x ≤
        ∑ k ∈ Finset.range n, (‖γ (x (k + 1)) - γ (x k)‖ +
          ε / 2 / (b - a + 1) * (x (k + 1) - x k)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have hw0 : 0 ≤ x (k + 1) - x k := sub_nonneg.2 (hstep k)
      have hi := hint _ _ (hm k hk.le).1 (hstep k) (hm (k + 1) hk).2
      have h4 : γ (x (k + 1)) - γ (x k) - (x (k + 1) - x k) • γ' (x k) =
          ∫ t in x k..x (k + 1), (γ' t - γ' (x k)) := by
        rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
          intervalIntegral.integral_const,
          hftc _ _ (hm k hk.le).1 (hstep k) (hm (k + 1) hk).2]
      have h5 : ‖γ (x (k + 1)) - γ (x k) - (x (k + 1) - x k) • γ' (x k)‖ ≤
          ε / 2 / (b - a + 1) * |x (k + 1) - x k| := by
        rw [h4]
        refine intervalIntegral.norm_integral_le_of_norm_le_const
          fun t ht => ?_
        rw [uIoc_of_le (hstep k)] at ht
        have hmt : t ∈ Icc a b := ⟨(hm k hk.le).1.trans ht.1.le,
          ht.2.trans (hm (k + 1) hk).2⟩
        have := H₁ t hmt (x k) (hm k hk.le) (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          have h6 := hw k
          have h7 := hs.trans_le (min_le_left _ _)
          linarith [ht.2])
        rw [dist_eq_norm] at this
        exact this.le
      rw [abs_of_nonneg hw0] at h5
      have h6 := norm_sub_norm_le ((x (k + 1) - x k) • γ' (x k))
        (γ (x (k + 1)) - γ (x k))
      rw [norm_sub_rev (_ • _) _, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hw0] at h6
      show ‖γ' (x k)‖ * (x (k + 1) - x k) ≤ _
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
      hc.first, hc.last] at h3
    have h4 : ε / 2 / (b - a + 1) * (b - a) ≤ ε / 2 := by
      have h5 : 0 < b - a + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ h5]
      nlinarith
    have h5 := (abs_lt.1 h1).1
    linarith

/-- The same theorem in the words of Mathlib, where the least upper bound of
the inscribed polygons is called `arcLength`. -/
theorem curve_arcLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) :
    arcLength γ a b = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  obtain ⟨hub, hlub⟩ := curve_length hab hγ hd hγ'
  have he : ∀ (n : ℕ) (x : ℕ → ℝ),
      ∑ k ∈ Finset.range n, edist (γ (x (k + 1))) (γ (x k)) =
        ENNReal.ofReal
          (∑ k ∈ Finset.range n, ‖γ (x (k + 1)) - γ (x k)‖) := fun n x => by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun k _ => by
      rw [edist_dist, dist_eq_norm]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨n, u, hu, hus⟩
    show ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤ _
    rw [he]
    refine ENNReal.ofReal_le_ofReal ?_
    set x : ℕ → ℝ := fun k =>
      if k = 0 then a else if k = n + 2 then b else u (k - 1) with hx
    have hx0 : x 0 = a := by simp [hx]
    have hxn : x (n + 2) = b := by simp [hx]
    have hxi : ∀ i ≤ n, x (i + 1) = u i := fun i hi => by
      have h1 : i ≠ n + 1 := by omega
      simp [hx, h1]
    have hmono : ∀ k < n + 2, x k ≤ x (k + 1) := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · rw [hx0, hxi 0 (Nat.zero_le n)]
        exact (hus 0).1
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rcases Nat.lt_or_ge i n with h1 | h1
        · rw [hxi i h1.le, hxi (i + 1) h1]
          exact hu (Nat.le_succ i)
        · obtain rfl : i = n := by omega
          rw [hxi i le_rfl, hxn]
          exact (hus i).2
    have h1 := hub ⟨n + 2, x, hx0, hxn, hmono, rfl⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h1
    have h2 : ∑ k ∈ Finset.range n, ‖γ (x (k + 1 + 1)) - γ (x (k + 1))‖ =
        ∑ k ∈ Finset.range n, ‖γ (u (k + 1)) - γ (u k)‖ :=
      Finset.sum_congr rfl fun k hk => by
        have hk := Finset.mem_range.1 hk
        rw [hxi (k + 1) hk, hxi k hk.le]
    rw [h2] at h1
    linarith [norm_nonneg (γ (x (0 + 1)) - γ (x 0)),
      norm_nonneg (γ (x (n + 1 + 1)) - γ (x (n + 1)))]
  · rcases eq_or_ne (arcLength γ a b) ⊤ with h | h
    · rw [h]
      exact le_top
    · rw [← ENNReal.ofReal_toReal h]
      refine ENNReal.ofReal_le_ofReal (hlub ?_)
      rintro L ⟨n, x, h0, hn, hx, rfl⟩
      have hc : IsCut a b n x x := ⟨h0, hn, fun k hk => ⟨le_rfl, hx k hk⟩⟩
      have h1 := eVariationOn.sum_le_of_monotoneOn_Iic (f := γ)
        (s := Icc a b) (n := n) (u := x)
        (fun j _ k hk hjk => cut_mono hc k hk j hjk) (cut_mem hc)
      rw [he] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal h).1 h1

/-- **Length of a graph.** If `f` has a continuous derivative, the graph of
`f` over `[a, b]` has the length `∫ √(1 + f′ x ²) dx`. -/
theorem graph_length {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    arcLength (fun x : ℝ => (x + f x * Complex.I : ℂ)) a b =
      ENNReal.ofReal (∫ x in a..b, √(1 + f' x ^ 2)) := by
  have h1 : ContinuousOn (fun x => (f x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have h2 : ContinuousOn (fun x => (f' x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hf'
  rw [curve_arcLength (γ := fun x : ℝ => (x + f x * Complex.I : ℂ))
    (γ' := fun x => (1 + f' x * Complex.I : ℂ)) hab
    (Complex.continuous_ofReal.continuousOn.add
      (h1.mul continuousOn_const))
    (fun x hx => ((hasDerivAt_id x).ofReal_comp).fun_add
      ((hd x hx).ofReal_comp.mul_const Complex.I))
    (continuousOn_const.add (h2.mul continuousOn_const))]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  show ‖(1 + f' x * Complex.I : ℂ)‖ = _
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- **A hanging chain** `y = cosh x`: over `[0, b]` it has the length
`sinh b`, because `1 + sinh² = cosh²`. For `b = 1` this is `1.1752`, and the
chord between the two ends is `1.138` long. -/
theorem chain_length : (∀ b : ℝ, 0 ≤ b →
      arcLength (fun x : ℝ => (x + cosh x * Complex.I : ℂ)) 0 b =
        ENNReal.ofReal (sinh b)) ∧
    (1.1752 < sinh 1 ∧ sinh 1 < 1.17525) ∧
    1.1379 < √(1 + (cosh 1 - cosh 0) ^ 2) ∧
    √(1 + (cosh 1 - cosh 0) ^ 2) < 1.138 := by
  have h9 := Real.exp_one_gt_d9
  have h9' := Real.exp_one_lt_d9
  have hi : exp (-1) = 1 / exp 1 := by rw [Real.exp_neg, one_div]
  have h1 : 0.36787944 < exp (-1) := by
    rw [hi, lt_div_iff₀ (by positivity)]; nlinarith
  have h2 : exp (-1) < 0.36787945 := by
    rw [hi, div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨fun b hb => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := graph_length (f := cosh) (f' := sinh) hb
      Real.continuous_cosh.continuousOn (fun x _ => Real.hasDerivAt_cosh x)
      Real.continuous_sinh.continuousOn
    push_cast at h ⊢
    rw [h]
    congr 1
    have h3 : ∀ x : ℝ, √(1 + sinh x ^ 2) = cosh x := fun x => by
      rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos x).le]
    simp only [h3]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Real.hasDerivAt_sinh x)
      (Real.continuous_cosh.intervalIntegrable _ _), Real.sinh_zero,
      sub_zero]
  · rw [Real.sinh_eq]; linarith
  · rw [Real.sinh_eq]; linarith
  · rw [Real.cosh_zero, Real.cosh_eq]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  · rw [Real.cosh_zero, Real.cosh_eq]
    refine (Real.sqrt_lt' (by norm_num)).2 ?_
    nlinarith

/-- **Length in polar coordinates**: the curve `ρ φ (cos φ, sin φ)` has the
speed `√(ρ² + ρ′²)`, and its length is the integral of this speed. -/
theorem polar_length {ρ ρ' : ℝ → ℝ} {α β : ℝ} (h : α ≤ β)
    (hd : ∀ φ ∈ Icc α β, HasDerivAt ρ (ρ' φ) φ)
    (hc : ContinuousOn ρ' (Icc α β)) :
    arcLength (fun φ : ℝ => (ρ φ * (cos φ + sin φ * Complex.I) : ℂ)) α β =
      ENNReal.ofReal (∫ φ in α..β, √(ρ φ ^ 2 + ρ' φ ^ 2)) := by
  let γ : ℝ → ℂ := fun φ => ρ φ * (cos φ + sin φ * Complex.I)
  have he : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => (cos φ + sin φ * Complex.I : ℂ))
      (-sin φ + cos φ * Complex.I) φ := fun φ => by
    have h1 := (Real.hasDerivAt_cos φ).ofReal_comp
    have h2 := (Real.hasDerivAt_sin φ).ofReal_comp.mul_const Complex.I
    have := h1.fun_add h2
    push_cast at this ⊢
    exact this
  have hρ : ContinuousOn ρ (Icc α β) := fun φ hφ =>
    (hd φ hφ).continuousAt.continuousWithinAt
  have hγ : ∀ φ ∈ Icc α β, HasDerivAt γ
      (ρ' φ * (cos φ + sin φ * Complex.I) +
        ρ φ * (-sin φ + cos φ * Complex.I)) φ := fun φ hφ =>
    (hd φ hφ).ofReal_comp.fun_mul (he φ)
  have hγ' : ContinuousOn (fun φ : ℝ =>
      (ρ' φ * (cos φ + sin φ * Complex.I) +
        ρ φ * (-sin φ + cos φ * Complex.I) : ℂ)) (Icc α β) := by
    have h1 : ContinuousOn (fun φ => (ρ' φ : ℂ)) (Icc α β) :=
      Complex.continuous_ofReal.comp_continuousOn hc
    have h2 : ContinuousOn (fun φ => (ρ φ : ℂ)) (Icc α β) :=
      Complex.continuous_ofReal.comp_continuousOn hρ
    exact (h1.mul (by fun_prop)).add (h2.mul (by fun_prop))
  refine (curve_arcLength h
    (fun φ hφ => (hγ φ hφ).continuousAt.continuousWithinAt)
    (fun φ hφ => hγ φ (Ioo_subset_Icc_self hφ)) hγ').trans ?_
  congr 1
  refine (intervalIntegral.integral_congr fun φ _ => ?_).symm
  show √(ρ φ ^ 2 + ρ' φ ^ 2) = ‖_‖
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  linear_combination -(ρ φ ^ 2 + ρ' φ ^ 2) * Real.sin_sq_add_cos_sq φ

/-- **Slices.** If the slice of a body `S` at the place `x` has the area
`A x`, continuous on `[a, b]`, and is empty outside `[a, b]`, then the volume
of `S` is the integral of `A`. For a region `S` in the plane the slices are
segments and `A x` is their length. -/
theorem slices {E : Type*} [MeasureSpace E] [SFinite (volume : Measure E)]
    {S : Set (ℝ × E)} (hS : MeasurableSet S) {A : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (h0 : ∀ x ∈ Icc a b, 0 ≤ A x)
    (h : ∀ x ∈ Icc a b, volume {y | (x, y) ∈ S} = ENNReal.ofReal (A x))
    (hout : ∀ x ∉ Icc a b, {y | (x, y) ∈ S} = ∅) :
    volume S = ENNReal.ofReal (∫ x in a..b, A x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hA.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ h0)),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx]
    exact h x hx
  · rw [indicator_of_notMem hx]
    show volume {y | (x, y) ∈ S} = 0
    rw [hout x hx, measure_empty]

/-- **Area between two graphs** `f ≤ g` over `[a, b]`. -/
theorem area_between {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    volume {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ f q.1 ≤ q.2 ∧ q.2 ≤ g q.1} =
      ENNReal.ofReal (∫ x in a..b, (g x - f x)) := by
  have hcl : IsClosed
      {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ f q.1 ≤ q.2 ∧ q.2 ≤ g q.1} := by
    have hs : IsClosed (Prod.fst ⁻¹' Icc a b : Set (ℝ × ℝ)) :=
      isClosed_Icc.preimage continuous_fst
    have h1 : ContinuousOn (fun q : ℝ × ℝ => f q.1) (Prod.fst ⁻¹' Icc a b) :=
      hf.comp continuousOn_fst fun q hq => hq
    have h2 : ContinuousOn (fun q : ℝ × ℝ => g q.1) (Prod.fst ⁻¹' Icc a b) :=
      hg.comp continuousOn_fst fun q hq => hq
    have h3 := (hs.isClosed_le h1 continuousOn_snd).inter
      (hs.isClosed_le continuousOn_snd h2)
    convert h3 using 1
    ext q
    constructor
    · exact fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩
    · exact fun h => ⟨h.1.1, h.1.2, h.2.2⟩
  refine slices hcl.measurableSet hab (hg.sub hf)
    (fun x hx => sub_nonneg.2 (h x hx)) (fun x hx => ?_) fun x hx => ?_
  · have : {y : ℝ | (x, y) ∈
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ f q.1 ≤ q.2 ∧ q.2 ≤ g q.1}} =
        Icc (f x) (g x) := by
      ext y; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [this, Real.volume_Icc]
  · ext y
    exact ⟨fun h => hx h.1, fun h => h.elim⟩

/-- **Volume of revolution**: the graph of `f ≥ 0` over `[a, b]` turns about
the axis. The plane of a slice is the complex plane, and the slice at `x` is
the disc of radius `f x`. -/
theorem volume_revolution {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    volume {q : ℝ × ℂ | q.1 ∈ Icc a b ∧ ‖q.2‖ ≤ f q.1} =
      ENNReal.ofReal (∫ x in a..b, π * f x ^ 2) := by
  have hcl : IsClosed {q : ℝ × ℂ | q.1 ∈ Icc a b ∧ ‖q.2‖ ≤ f q.1} := by
    have hs : IsClosed (Prod.fst ⁻¹' Icc a b : Set (ℝ × ℂ)) :=
      isClosed_Icc.preimage continuous_fst
    have h1 : ContinuousOn (fun q : ℝ × ℂ => f q.1) (Prod.fst ⁻¹' Icc a b) :=
      hf.comp continuousOn_fst fun q hq => hq
    exact hs.isClosed_le continuousOn_snd.norm h1
  refine slices hcl.measurableSet hab (continuousOn_const.mul (hf.pow 2))
    (fun x _ => by positivity) (fun x hx => ?_) fun x hx => ?_
  · have : {y : ℂ | (x, y) ∈ {q : ℝ × ℂ | q.1 ∈ Icc a b ∧ ‖q.2‖ ≤ f q.1}} =
        Metric.closedBall 0 (f x) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [this, Complex.volume_closedBall, ← ENNReal.ofReal_pow (h0 x hx),
      mul_comm, ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  · ext y
    exact ⟨fun h => hx h.1, fun h => h.elim⟩

/-! ### Bodies -/

private lemma half_disc {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in (-r)..r, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 2 := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => √(r ^ 2 - x ^ 2)) (a := -1) (b := 1) r
  rw [mul_neg, mul_one] at h
  rw [← h, smul_eq_mul]
  have h2 : ∀ u ∈ uIcc (-1 : ℝ) 1, √(r ^ 2 - (r * u) ^ 2) =
      r * √(1 - u ^ 2) := by
    intro u _
    rw [show r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  rw [intervalIntegral.integral_congr h2,
    intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

/-- **The ball** of radius `r` by slices: discs of area `π (r² - x²)`. -/
theorem ball_volume {r : ℝ} (hr : 0 ≤ r) :
    volume {q : ℝ × ℂ | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (4 * π * r ^ 3 / 3) := by
  have h := volume_revolution (f := fun x => √(r ^ 2 - x ^ 2))
    (by linarith : -r ≤ r) (by fun_prop) fun x _ => Real.sqrt_nonneg _
  have hs : {q : ℝ × ℂ | q.1 ∈ Icc (-r) r ∧ ‖q.2‖ ≤ √(r ^ 2 - q.1 ^ 2)} =
      {q : ℝ × ℂ | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ r ^ 2} := by
    ext ⟨x, w⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hw⟩
      have h1 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 := (Real.le_sqrt (norm_nonneg w) h1).1 hw
      linarith
    · intro hq
      have h1 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [sq_nonneg ‖w‖]
      refine ⟨abs_le.1 (abs_le_of_sq_le_sq (by linarith) hr), ?_⟩
      exact (Real.le_sqrt (norm_nonneg w) h1).2 (by linarith)
  rw [hs] at h
  rw [h]
  congr 1
  have h2 : ∀ x ∈ uIcc (-r) r, π * √(r ^ 2 - x ^ 2) ^ 2 =
      π * (r ^ 2 - x ^ 2) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
  rw [intervalIntegral.integral_congr h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  ring

/-- The watermelon of radius `10` cm: `4189` cubic centimetres. A rind of
`1` cm is `27.1` per cent of the whole; the surface `4 π r²` times `1` cm
would be `30` per cent. -/
theorem watermelon : |4 * π * 10 ^ 3 / 3 - 4189| < 0.5 ∧
    1 - (4 * π * 9 ^ 3 / 3) / (4 * π * 10 ^ 3 / 3) = 0.271 ∧
    4 * π * 10 ^ 2 * 1 / (4 * π * 10 ^ 3 / 3) = 0.3 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · field_simp
    norm_num
  · field_simp
    norm_num

/-- **The solid torus**: the points at distance at most `r` from a circle of
radius `R ≥ r`. The slice at the height `z` is a ring of area
`4 π R √(r² - z²)`, and the volume is `2 π² R r²`, the area `π r²` times the
way `2 π R` of its centre. -/
theorem torus_volume {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    volume {q : ℝ × ℂ | (‖q.2‖ - R) ^ 2 + q.1 ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (2 * π ^ 2 * R * r ^ 2) ∧
    2 * π ^ 2 * R * r ^ 2 = π * r ^ 2 * (2 * π * R) := by
  refine ⟨?_, by ring⟩
  have hcl : IsClosed {q : ℝ × ℂ | (‖q.2‖ - R) ^ 2 + q.1 ^ 2 ≤ r ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  rw [slices hcl.measurableSet (A := fun z => 4 * π * R * √(r ^ 2 - z ^ 2))
    (by linarith : -r ≤ r) (by fun_prop)
    (fun z _ => by have := hr.trans hR; positivity) (fun z hz => ?_)
    fun z hz => ?_]
  · rw [intervalIntegral.integral_const_mul, half_disc hr]
    congr 1
    ring
  · have h1 : 0 ≤ r ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    set s := √(r ^ 2 - z ^ 2) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt h1
    have hsR : s ≤ R := (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z]) hr
      |>.trans hR) |> (le_abs_self s).trans
    have hset : {w : ℂ | (z, w) ∈
        {q : ℝ × ℂ | (‖q.2‖ - R) ^ 2 + q.1 ^ 2 ≤ r ^ 2}} =
        Metric.closedBall 0 (R + s) \ Metric.ball 0 (R - s) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff,
        mem_ball_zero_iff, not_lt]
      constructor
      · intro h
        have h2 : (‖w‖ - R) ^ 2 ≤ s ^ 2 := by rw [hs2]; linarith
        have h3 := abs_le.1 (abs_le_of_sq_le_sq h2 hs0)
        exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
      · rintro ⟨h2, h3⟩
        have : (‖w‖ - R) ^ 2 ≤ s ^ 2 := by nlinarith
        rw [hs2] at this
        linarith
    have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal π :=
      (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
    rw [hset, measure_sdiff
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Complex.volume_closedBall, Complex.volume_ball, hpi,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    by_contra h
    have h2 : z ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (‖w‖ - R)]
    exact hz (abs_le.1 (abs_le_of_sq_le_sq h2 hr))

/-! ### Areas swept by a radius -/

private lemma lintegral_half_sq {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r in Ioc (0 : ℝ) c, ENNReal.ofReal r =
      ENNReal.ofReal (c ^ 2 / 2) := by
  have h1 : IntegrableOn (fun r : ℝ => r) (Ioc 0 c) volume :=
    continuous_id'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : 0 ≤ᵐ[volume.restrict (Ioc 0 c)] fun r : ℝ => r :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => hr.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal h1 h2,
    ← intervalIntegral.integral_of_le hc, integral_id]
  congr 1
  ring

private lemma polar_sector {ρ : ℝ → ℝ} {β : ℝ} (h1 : -π ≤ β) (h2 : β ≤ π)
    (hρ : ContinuousOn ρ (Icc (-π) β)) (h0 : ∀ φ ∈ Icc (-π) β, 0 ≤ ρ φ) :
    volume {z : ℂ | ∃ φ ∈ Icc (-π) β, ∃ r ∈ Icc 0 (ρ φ),
      z = r * (cos φ + sin φ * Complex.I)} =
      ENNReal.ofReal (∫ φ in (-π)..β, ρ φ ^ 2 / 2) := by
  set S := {z : ℂ | ∃ φ ∈ Icc (-π) β, ∃ r ∈ Icc 0 (ρ φ),
    z = r * (cos φ + sin φ * Complex.I)} with hS
  have hcomp : IsCompact S := by
    have h3 : S = (fun q : ℝ × ℝ => ((q.2 * ρ q.1 : ℝ) : ℂ) *
        (cos q.1 + sin q.1 * Complex.I)) '' (Icc (-π) β ×ˢ Icc 0 1) := by
      ext z
      constructor
      · rintro ⟨φ, hφ, r, hr, rfl⟩
        rcases (h0 φ hφ).eq_or_lt with h | h
        · refine ⟨(φ, 0), ⟨hφ, by simp⟩, ?_⟩
          have : r = 0 := le_antisymm (h ▸ hr.2) hr.1
          simp [this]
        · refine ⟨(φ, r / ρ φ), ⟨hφ, by have := hr.1; positivity,
            (div_le_one h).2 hr.2⟩, ?_⟩
          simp only [div_mul_cancel₀ _ h.ne']
      · rintro ⟨⟨φ, u⟩, ⟨hφ, hu⟩, rfl⟩
        have h4 := h0 φ hφ
        exact ⟨φ, hφ, u * ρ φ, ⟨mul_nonneg hu.1 h4,
          mul_le_of_le_one_left h4 hu.2⟩, rfl⟩
    rw [h3]
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    have h4 : ContinuousOn (fun q : ℝ × ℝ => ρ q.1)
        (Icc (-π) β ×ˢ Icc (0 : ℝ) 1) :=
      hρ.comp continuousOn_fst fun q hq => hq.1
    have h5 : ContinuousOn (fun q : ℝ × ℝ => ((q.2 * ρ q.1 : ℝ) : ℂ))
        (Icc (-π) β ×ˢ Icc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_snd.mul h4)
    exact h5.mul (by fun_prop)
  have key : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      (Complex.polarCoord.symm p ∈ S ↔ p.2 ∈ Icc (-π) β ∧ p.1 ≤ ρ p.2) := by
    rintro ⟨r, φ⟩ ⟨hr, hφ⟩
    have hr : 0 < r := hr
    have hφ : φ ∈ Ioo (-π) π := hφ
    rw [Complex.polarCoord_symm_apply]
    constructor
    · rintro ⟨φ', hφ', r', hr', he⟩
      have he : (r : ℂ) * (cos φ + sin φ * Complex.I) =
          r' * (cos φ' + sin φ' * Complex.I) := he
      have hn : ∀ s t : ℝ, 0 ≤ s →
          ‖(s : ℂ) * (cos t + sin t * Complex.I)‖ = s := by
        intro s t hs
        rw [Complex.ofReal_cos, Complex.ofReal_sin, norm_mul,
          Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs]
      have hrr : r = r' := by
        rw [← hn r φ hr.le, he, hn r' φ' hr'.1]
      subst hrr
      have ha : Complex.arg ((r : ℂ) * (cos φ + sin φ * Complex.I)) = φ := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
      rcases hφ'.1.eq_or_lt with h3 | h3
      · exfalso
        rw [he, ← h3, Real.cos_neg, Real.sin_neg, Real.cos_pi,
          Real.sin_pi] at ha
        have : (r : ℂ) * (((-1 : ℝ) : ℂ) + ((-0 : ℝ) : ℂ) * Complex.I) =
            ((-r : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.arg_ofReal_of_neg (by linarith)] at ha
        linarith [hφ.2]
      · have hb : Complex.arg ((r : ℂ) * (cos φ' + sin φ' * Complex.I)) =
            φ' := by
          rw [Complex.ofReal_cos, Complex.ofReal_sin]
          exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨h3, hφ'.2.trans h2⟩
        have : φ = φ' := by rw [← ha, he, hb]
        subst this
        exact ⟨hφ', hr'.2⟩
    · rintro ⟨h3, h4⟩
      exact ⟨φ, h3, r, ⟨hr.le, h4⟩, rfl⟩
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (-π) β ∧ p.1 ≤ ρ p.2} := by
    have hs : IsClosed (Prod.snd ⁻¹' Icc (-π) β : Set (ℝ × ℝ)) :=
      isClosed_Icc.preimage continuous_snd
    have h3 : ContinuousOn (fun q : ℝ × ℝ => ρ q.2)
        (Prod.snd ⁻¹' Icc (-π) β) :=
      hρ.comp continuousOn_snd fun q hq => hq
    exact (hs.isClosed_le continuousOn_fst h3).measurableSet
  set T := {p : ℝ × ℝ | p.2 ∈ Icc (-π) β ∧ p.1 ≤ ρ p.2} with hTdef
  have h3 : volume S = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      T.indicator (fun p => ENNReal.ofReal p.1) p := by
    rw [← lintegral_indicator_one hcomp.measurableSet,
      ← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun
      (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    by_cases h4 : p ∈ T
    · rw [indicator_of_mem h4, indicator_of_mem ((key p hp).2 h4)]
      simp
    · rw [indicator_of_notMem h4,
        indicator_of_notMem fun h => h4 ((key p hp).1 h)]
      simp
  have hin : ∀ φ ∈ Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ),
      T.indicator (fun p => ENNReal.ofReal p.1) (r, φ) =
      (Icc (-π) β).indicator (fun φ => ENNReal.ofReal (ρ φ ^ 2 / 2)) φ := by
    intro φ hφ
    by_cases h4 : φ ∈ Icc (-π) β
    · rw [indicator_of_mem h4]
      have h5 : ∀ r : ℝ, T.indicator (fun p => ENNReal.ofReal p.1) (r, φ) =
          (Iic (ρ φ)).indicator (fun r => ENNReal.ofReal r) r := by
        intro r
        by_cases h6 : r ≤ ρ φ
        · rw [indicator_of_mem (show (r, φ) ∈ T from ⟨h4, h6⟩),
            indicator_of_mem (mem_Iic.2 h6)]
        · rw [indicator_of_notMem fun h : (r, φ) ∈ T => h6 h.2,
            indicator_of_notMem fun h => h6 (mem_Iic.1 h)]
      simp only [h5]
      rw [setLIntegral_indicator measurableSet_Iic, inter_comm,
        Ioi_inter_Iic, lintegral_half_sq (h0 φ h4)]
    · rw [indicator_of_notMem h4]
      have h5 : ∀ r : ℝ,
          T.indicator (fun p => ENNReal.ofReal p.1) (r, φ) = 0 :=
        fun r => indicator_of_notMem (fun h : (r, φ) ∈ T => h4 h.1) _
      simp only [h5, lintegral_zero]
  have hmeas : Measurable (T.indicator fun p => ENNReal.ofReal p.1) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).indicator hT
  rw [h3, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm' _ hmeas,
    setLIntegral_congr_fun measurableSet_Ioo hin,
    setLIntegral_indicator measurableSet_Icc]
  have h4 : (Icc (-π) β ∩ Ioo (-π) π : Set ℝ) =ᵐ[volume] Ioc (-π) β := by
    have h5 : ∀ᵐ x : ℝ, x ≠ π := by simp [ae_iff, measure_singleton]
    filter_upwards [h5] with x hx
    exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h =>
      ⟨⟨h.1.le, h.2⟩, h.1, lt_of_le_of_ne (h.2.trans h2) hx⟩⟩
  have h5 : ContinuousOn (fun φ => ρ φ ^ 2 / 2) (Icc (-π) β) :=
    (hρ.pow 2).div_const 2
  rw [setLIntegral_congr h4, intervalIntegral.integral_of_le h1,
    ofReal_integral_eq_lintegral_ofReal
      (h5.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun φ => by positivity)]

/-- **Area in polar coordinates**: the region swept by the segments from the
origin to `r = ρ φ`, `α ≤ φ ≤ β ≤ α + 2 π`, has the area `½ ∫ ρ² dφ`. -/
theorem area_polar {ρ : ℝ → ℝ} {α β : ℝ} (h1 : α ≤ β) (h2 : β ≤ α + 2 * π)
    (hρ : ContinuousOn ρ (Icc α β)) (h0 : ∀ φ ∈ Icc α β, 0 ≤ ρ φ) :
    volume {z : ℂ | ∃ φ ∈ Icc α β, ∃ r ∈ Icc 0 (ρ φ),
      z = r * (cos φ + sin φ * Complex.I)} =
      ENNReal.ofReal (1 / 2 * ∫ φ in α..β, ρ φ ^ 2) := by
  obtain ⟨s, hs⟩ : ∃ s, s = α + π := ⟨_, rfl⟩
  have hmaps : ∀ φ ∈ Icc (-π) (β - s), φ + s ∈ Icc α β := fun φ hφ =>
    ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have h3 := polar_sector (ρ := fun φ => ρ (φ + s)) (β := β - s)
    (by linarith) (by linarith)
    (hρ.comp (by fun_prop) hmaps) fun φ hφ => h0 _ (hmaps φ hφ)
  have h4 : {z : ℂ | ∃ φ ∈ Icc α β, ∃ r ∈ Icc 0 (ρ φ),
      z = r * (cos φ + sin φ * Complex.I)} =
      rotation (Circle.exp s) '' {z : ℂ | ∃ φ ∈ Icc (-π) (β - s),
        ∃ r ∈ Icc 0 (ρ (φ + s)), z = r * (cos φ + sin φ * Complex.I)} := by
    have he : ∀ r φ : ℝ, rotation (Circle.exp s)
        (r * (cos φ + sin φ * Complex.I)) =
          r * (cos (φ + s) + sin (φ + s) * Complex.I) := by
      intro r φ
      rw [rotation_apply, Circle.coe_exp]
      push_cast
      rw [← Complex.exp_mul_I, ← Complex.exp_mul_I, add_mul,
        Complex.exp_add]
      ring
    ext z
    constructor
    · rintro ⟨φ, hφ, r, hr, rfl⟩
      refine ⟨_, ⟨φ - s, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, r, ?_,
        rfl⟩, ?_⟩
      · rwa [sub_add_cancel]
      · rw [he, sub_add_cancel]
    · rintro ⟨_, ⟨φ, hφ, r, hr, rfl⟩, rfl⟩
      exact ⟨φ + s, hmaps φ hφ, r, hr, he r φ⟩
  rw [h4, LinearIsometryEquiv.image_eq_preimage_symm,
    (rotation (Circle.exp s)).symm.measurePreserving.measure_preimage_emb
      (rotation (Circle.exp s)).symm.toHomeomorph.measurableEmbedding, h3]
  congr 1
  have h5 := intervalIntegral.integral_comp_add_right
    (fun φ => ρ φ ^ 2 / 2) (a := -π) (b := β - s) s
  rw [sub_add_cancel, show -π + s = α by rw [hs]; ring] at h5
  rw [h5, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun φ _ => by ring

/-- **A motion in polar coordinates**, `x = ρ cos φ`, `y = ρ sin φ`: the
velocity has the part `ρ′` along the radius and `ρ φ′` across it. So the
square of the speed is `ρ′² + ρ² φ′²`, and `x y′ - y x′ = ρ² φ′`. -/
theorem polar_motion {ρ φ : ℝ → ℝ} {ρ' φ' t : ℝ} (hρ : HasDerivAt ρ ρ' t)
    (hφ : HasDerivAt φ φ' t) :
    let x' := ρ' * cos (φ t) - ρ t * φ' * sin (φ t)
    let y' := ρ' * sin (φ t) + ρ t * φ' * cos (φ t)
    HasDerivAt (fun t => ρ t * cos (φ t)) x' t ∧
    HasDerivAt (fun t => ρ t * sin (φ t)) y' t ∧
    x' ^ 2 + y' ^ 2 = ρ' ^ 2 + ρ t ^ 2 * φ' ^ 2 ∧
    ρ t * cos (φ t) * y' - ρ t * sin (φ t) * x' = ρ t ^ 2 * φ' := by
  intro x' y'
  have h := Real.sin_sq_add_cos_sq (φ t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hρ.fun_mul hφ.cos using 1
    simp only [x']
    ring
  · convert hρ.fun_mul hφ.sin using 1
    simp only [y']
    ring
  · simp only [x', y']
    linear_combination (ρ' ^ 2 + ρ t ^ 2 * φ' ^ 2) * h
  · simp only [x', y']
    linear_combination (ρ t ^ 2 * φ') * h

/-- **The law of areas.** If the point `r = ρ φ` moves along the curve with
the angle `φ t`, the area swept by its radius grows at the rate
`½ r² φ′`. -/
theorem law_of_areas {ρ φ : ℝ → ℝ} {φ₀ φ' t : ℝ} (hρ : Continuous ρ)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun t => 1 / 2 * ∫ θ in φ₀..φ t, ρ θ ^ 2)
      (1 / 2 * ρ (φ t) ^ 2 * φ') t := by
  have h1 : HasDerivAt (fun x => ∫ θ in φ₀..x, ρ θ ^ 2) (ρ (φ t) ^ 2)
      (φ t) := by
    have := area_is_primitive ordConnected_univ
      (hρ.pow 2).continuousOn (mem_univ φ₀) (φ t) (mem_univ _)
    simpa [hasDerivWithinAt_univ] using this
  rw [mul_assoc]
  exact (h1.comp t hφ).const_mul (1 / 2)

/-- **The area of an ellipse** in polar coordinates from the focus: the
region inside `r = p / (1 + e cos φ)`, `0 ≤ e < 1`, has the area `π a b` with
the half-axes `a = p / (1 - e²)` and `b = p / √(1 - e²)`, for which
`p = b² / a`. -/
theorem ellipse_area {p e : ℝ} (hp : 0 < p) (h0 : 0 ≤ e) (h1 : e < 1) :
    let a := p / (1 - e ^ 2)
    let b := p / √(1 - e ^ 2)
    1 / 2 * ∫ φ in (0 : ℝ)..2 * π, (p / (1 + e * cos φ)) ^ 2 = π * a * b ∧
    volume {z : ℂ | ∃ φ ∈ Icc 0 (2 * π), ∃ r ∈ Icc 0 (p / (1 + e * cos φ)),
      z = r * (cos φ + sin φ * Complex.I)} = ENNReal.ofReal (π * a * b) ∧
    p = b ^ 2 / a := by
  intro a b
  have he : |e| < 1 := by rwa [abs_of_nonneg h0]
  have hD : 0 < 1 - e ^ 2 := by simpa using sq_pos_den he
  have hs : 0 < √(1 - e ^ 2) := Real.sqrt_pos.2 hD
  have hs2 : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt hD.le
  have hA : 1 / 2 * ∫ φ in (0 : ℝ)..2 * π, (p / (1 + e * cos φ)) ^ 2 =
      π * a * b := by
    have h2 : ∀ φ ∈ uIcc (0 : ℝ) (2 * π), (p / (1 + e * cos φ)) ^ 2 =
        p ^ 2 * (1 / (1 + e * cos φ) ^ 2) := by
      intro φ _
      have := (cos_pos_den he φ).ne'
      field_simp
    rw [intervalIntegral.integral_congr h2,
      intervalIntegral.integral_const_mul, orbit_integral h0 h1]
    simp only [a, b]
    have := hD.ne'
    field_simp
  refine ⟨hA, ?_, ?_⟩
  · rw [area_polar (ρ := fun φ => p / (1 + e * cos φ))
      Real.two_pi_pos.le (by linarith) ?_
      fun φ _ => (div_pos hp (cos_pos_den he φ)).le, hA]
    have := cont_inv (g := fun φ => 1 + e * cos φ) (by fun_prop)
      fun x => (cos_pos_den he x).ne'
    have h3 := this.const_mul p
    simp only [mul_one_div] at h3
    exact h3.continuousOn
  · simp only [a, b]
    have := hD.ne'
    rw [div_pow, hs2]
    field_simp

/-- **Kepler's third law.** On the ellipse `r = p / (1 + e cos φ)` with
`p = L² / (G M)` let the law of areas `r² φ′ = L` hold, and let `T > 0` be the
time of one turn. Then `T² = 4 π² a³ / (G M)`, where `a = p / (1 - e²)`. -/
theorem kepler_third {GM L e T : ℝ} {φ φ' : ℝ → ℝ} (hG : 0 < GM)
    (hL : 0 < L) (h0 : 0 ≤ e) (h1 : e < 1) (hT : 0 < T)
    (hd : ∀ t, HasDerivAt φ (φ' t) t)
    (harea : ∀ t, (L ^ 2 / GM / (1 + e * cos (φ t))) ^ 2 * φ' t = L)
    (hturn : φ T = φ 0 + 2 * π) :
    T ^ 2 = 4 * π ^ 2 * (L ^ 2 / GM / (1 - e ^ 2)) ^ 3 / GM := by
  set p := L ^ 2 / GM with hp
  have hp0 : 0 < p := by positivity
  have he : |e| < 1 := by rwa [abs_of_nonneg h0]
  have hD : 0 < 1 - e ^ 2 := by simpa using sq_pos_den he
  have hs : 0 < √(1 - e ^ 2) := Real.sqrt_pos.2 hD
  have hs2 : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt hD.le
  have hφ : Continuous φ :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hden := fun t => cos_pos_den he (φ t)
  have hφ' : ∀ t, φ' t = L / p ^ 2 * (1 + e * cos (φ t)) ^ 2 := by
    intro t
    have h2 := harea t
    have := (hden t).ne'
    field_simp at h2 ⊢
    linarith
  have hcf : Continuous φ' := by
    have : φ' = fun t => L / p ^ 2 * (1 + e * cos (φ t)) ^ 2 := funext hφ'
    rw [this]
    fun_prop
  have hcg : Continuous fun θ : ℝ => (p / (1 + e * cos θ)) ^ 2 := by
    have h2 := (cont_inv (g := fun φ => 1 + e * cos φ) (by fun_prop)
      fun x => (cos_pos_den he x).ne').const_mul p
    simp only [mul_one_div] at h2
    exact h2.pow 2
  have hsub := substitution (f := fun θ => (p / (1 + e * cos θ)) ^ 2)
    hT.le hφ.continuousOn (fun t _ => hd t) hcf.continuousOn
    hcg.continuousOn
  have hLT : ∫ t in (0 : ℝ)..T,
      (p / (1 + e * cos (φ t))) ^ 2 * φ' t = L * T := by
    rw [intervalIntegral.integral_congr fun t _ => harea t,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hper : Function.Periodic (fun θ : ℝ => (p / (1 + e * cos θ)) ^ 2)
      (2 * π) := fun θ => by simp only [Real.cos_add_two_pi]
  rw [hLT, hturn, hper.intervalIntegral_add_eq (φ 0) 0, zero_add] at hsub
  have hell := (ellipse_area hp0 h0 h1).1
  have hkey : L * T = 2 * (π * (p / (1 - e ^ 2)) * (p / √(1 - e ^ 2))) := by
    rw [hsub, ← hell]; ring
  have hT2 : T = 2 * (π * (p / (1 - e ^ 2)) * (p / √(1 - e ^ 2))) / L := by
    rw [← hkey, mul_div_cancel_left₀ _ hL.ne']
  have hGM : GM = L ^ 2 / p := by rw [hp]; field_simp
  rw [hT2, hGM]
  have := hD.ne'
  simp only [div_pow, mul_pow, hs2]
  field_simp
  ring

/-- The year from Kepler's law, with `G M = 1.3271244 · 10²⁰` for the Sun
and `a = 1.495978707 · 10¹¹` metres is `365.257` days of `86400` seconds. The
year of Mars, `a₂ / a₁ = 1.5237`, is `1.8808` times as long. The measured
years, `686.98` and `365.26` days, have the same quotient. -/
theorem kepler_numbers {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (h : T ^ 2 = 4 * π ^ 2 * 1.495978707e11 ^ 3 / 1.3271244e20)
    (h' : T' ^ 2 =
      4 * π ^ 2 * (1.5237 * 1.495978707e11) ^ 3 / 1.3271244e20) :
    (365.2565 * 86400 < T ∧ T < 365.2575 * 86400) ∧
    (1.88075 < T' / T ∧ T' / T < 1.88085) ∧
    1.88075 < (686.98 : ℝ) / 365.26 ∧ (686.98 : ℝ) / 365.26 < 1.88085 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 : π ^ 2 < 3.141593 ^ 2 := by nlinarith
  have h4 : 3.141592 ^ 2 < π ^ 2 := by nlinarith
  have hr : (T' / T) ^ 2 = 1.5237 ^ 3 := by
    rw [div_pow, h, h']
    have := Real.pi_ne_zero
    field_simp
  have hpos : 0 < T' / T := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by norm_num, by norm_num⟩
  · by_contra hc
    have hc := not_lt.1 hc
    have h5 : T ^ 2 ≤ (365.2565 * 86400) ^ 2 := by nlinarith
    rw [h] at h5
    norm_num at h5 h4
    linarith
  · by_contra hc
    have hc := not_lt.1 hc
    have h5 : (365.2575 * 86400) ^ 2 ≤ T ^ 2 := by nlinarith
    rw [h] at h5
    norm_num at h5 h3
    linarith
  · by_contra hc
    have hc := not_lt.1 hc
    have h5 : (T' / T) ^ 2 ≤ 1.88075 ^ 2 := by nlinarith
    rw [hr] at h5
    norm_num at h5
  · by_contra hc
    have hc := not_lt.1 hc
    have h5 : 1.88085 ^ 2 ≤ (T' / T) ^ 2 := by nlinarith
    rw [hr] at h5
    norm_num at h5

/-! ## Separation of variables -/

private lemma one_sign {g : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : ContinuousOn g J) (h0 : ∀ η ∈ J, g η ≠ 0) :
    (∀ η ∈ J, 0 < g η) ∨ ∀ η ∈ J, g η < 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := h
  have h1 : (g '' J).OrdConnected :=
    (hJ.isPreconnected.image g hg).ordConnected
  obtain ⟨w, hw, hw0⟩ := h1.out (mem_image_of_mem g hu)
    (mem_image_of_mem g hv) ⟨hu', hv'⟩
  exact h0 w hw hw0

private lemma inv_strict {g : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : ContinuousOn g J) (h0 : ∀ η ∈ J, 0 < g η) {c : ℝ} (hc : c ∈ J) :
    StrictMonoOn (fun u => ∫ η in c..u, 1 / g η) J := by
  intro u hu v hv huv
  have hg' : ContinuousOn (fun η => 1 / g η) J := by
    simp only [one_div]
    exact hg.inv₀ fun η hη => (h0 η hη).ne'
  have h1 := pieces hJ hg' hc hu hv
  have h2 : 0 < ∫ η in u..v, 1 / g η := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hg'.mono (hJ.uIcc_subset hu hv)).intervalIntegrable
      (fun η hη => ?_) huv
    have := h0 η (hJ.out hu hv (Ioo_subset_Icc_self hη))
    positivity
  show ∫ η in c..u, 1 / g η < ∫ η in c..v, 1 / g η
  linarith

private lemma inv_injective {g : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : ContinuousOn g J) (h0 : ∀ η ∈ J, g η ≠ 0) {c : ℝ} (hc : c ∈ J) :
    StrictMonoOn (fun u => ∫ η in c..u, 1 / g η) J ∨
      StrictMonoOn (fun u => -∫ η in c..u, 1 / g η) J := by
  rcases one_sign hJ hg h0 with h | h
  · exact Or.inl (inv_strict hJ hg h hc)
  · refine Or.inr ?_
    have h1 := inv_strict hJ hg.neg (fun η hη => neg_pos.2 (h η hη)) hc
    have h2 : (fun u => -∫ η in c..u, 1 / g η) =
        fun u => ∫ η in c..u, 1 / (-g) η := by
      funext u
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun η _ => ?_
      show -(1 / g η) = 1 / -g η
      rw [div_neg]
    rw [h2]
    exact h1

private lemma continuous_of_strict {G F y : ℝ → ℝ} {I J : Set ℝ}
    (hJ : IsOpen J) (hG : StrictMonoOn G J) {x : ℝ} (hI : I ∈ 𝓝 x)
    (hF : ContinuousAt F x) (hy : ∀ t ∈ I, y t ∈ J)
    (h : ∀ t ∈ I, G (y t) = F t) : ContinuousAt y x := by
  have hx : x ∈ I := mem_of_mem_nhds hI
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1 hJ (y x) (hy x hx)
  set η := min (ε / 2) (δ / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hη2 : η < δ := (min_le_right _ _).trans_lt (by linarith)
  have hl : y x - η ∈ J := hs (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hr : y x + η ∈ J := hs (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h1 : G (y x - η) < F x := by
    rw [← h x hx]; exact hG hl (hy x hx) (by linarith)
  have h2 : F x < G (y x + η) := by
    rw [← h x hx]; exact hG (hy x hx) hr (by linarith)
  filter_upwards [hI, hF.eventually_const_lt h1, hF.eventually_lt_const h2]
    with t ht h3 h4
  rw [← h t ht] at h3 h4
  have h5 := (hG.lt_iff_lt hl (hy t ht)).1 h3
  have h6 := (hG.lt_iff_lt (hy t ht) hr).1 h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Separation of variables.** Let `f` be continuous on the open interval
`I`, let `g` be continuous and without zeros on the open interval `J`, and
let `y` take `I` into `J`. Then `y` solves `y′ = f x · g y` on `I` exactly if
`∫ dη / g η` from `y x₀` to `y x` equals `∫ f ξ dξ` from `x₀` to `x` for
every `x` in `I`. -/
theorem separation {f g y : ℝ → ℝ} {I J : Set ℝ} (hI : I.OrdConnected)
    (hIo : IsOpen I) (hJ : J.OrdConnected) (hJo : IsOpen J)
    (hf : ContinuousOn f I) (hg : ContinuousOn g J)
    (h0 : ∀ η ∈ J, g η ≠ 0) (hy : ∀ x ∈ I, y x ∈ J) {x₀ : ℝ}
    (hx₀ : x₀ ∈ I) :
    (∀ x ∈ I, HasDerivAt y (f x * g (y x)) x) ↔
      ∀ x ∈ I, ∫ η in y x₀..y x, 1 / g η = ∫ ξ in x₀..x, f ξ := by
  have hg' : ContinuousOn (fun η => 1 / g η) J := by
    simp only [one_div]
    exact hg.inv₀ h0
  have hG : ∀ η ∈ J, HasDerivAt (fun u => ∫ η in y x₀..u, 1 / g η)
      (1 / g η) η := fun η hη =>
    (area_is_primitive hJ hg' (hy x₀ hx₀) η hη).hasDerivAt (hJo.mem_nhds hη)
  have hF : ∀ x ∈ I, HasDerivAt (fun u => ∫ ξ in x₀..u, f ξ) (f x) x :=
    fun x hx => (area_is_primitive hI hf hx₀ x hx).hasDerivAt
      (hIo.mem_nhds hx)
  constructor
  · intro h
    have h1 : IsPrimitive (fun x => ∫ η in y x₀..y x, 1 / g η) f I := by
      intro x hx
      have h2 := (hG (y x) (hy x hx)).comp x (h x hx)
      have h3 : 1 / g (y x) * (f x * g (y x)) = f x := by
        have := h0 _ (hy x hx)
        field_simp
      rw [h3] at h2
      exact h2.hasDerivWithinAt
    obtain ⟨C, hC⟩ := (primitives_differ hI
      fun x hx => (hF x hx).hasDerivWithinAt).1 h1
    have h4 := hC x₀ hx₀
    simp only [intervalIntegral.integral_same, zero_add] at h4
    intro x hx
    have h5 := hC x hx
    rwa [← h4, add_zero] at h5
  · intro h x hx
    have hgx := h0 _ (hy x hx)
    have hyc : ContinuousAt y x := by
      rcases inv_injective hJ hg h0 (hy x₀ hx₀) with hm | hm
      · exact continuous_of_strict hJo hm (hIo.mem_nhds hx)
          (hF x hx).continuousAt hy h
      · exact continuous_of_strict hJo hm (hIo.mem_nhds hx)
          (hF x hx).continuousAt.neg hy
          fun t ht => congrArg Neg.neg (h t ht)
    have hst : HasStrictDerivAt (fun u => ∫ η in y x₀..u, 1 / g η)
        (1 / g (y x)) (y x) := by
      refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (f' := fun η => 1 / g η) ?_ (hg'.continuousAt
          (hJo.mem_nhds (hy x hx)))
      filter_upwards [hJo.mem_nhds (hy x hx)] with η hη using hG η hη
    have hne : 1 / g (y x) ≠ 0 := one_div_ne_zero hgx
    have h1 := (hst.to_localInverse hne).hasDerivAt
    have h2 := hyc.eventually (hst.eventually_left_inverse hne)
    rw [h x hx] at h1
    have h3 := h1.comp x (hF x hx)
    have h4 : (1 / g (y x))⁻¹ * f x = f x * g (y x) := by
      field_simp
    rw [h4] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h2, hIo.mem_nhds hx] with t ht htI
    rw [Function.comp, ← h t htI]
    exact ht.symm

/-- Two solutions with values in `J` and the same initial value are equal:
where `g` has no zero, the initial value decides. -/
theorem separation_unique {f g y z : ℝ → ℝ} {I J : Set ℝ}
    (hI : I.OrdConnected) (hIo : IsOpen I) (hJ : J.OrdConnected)
    (hJo : IsOpen J) (hf : ContinuousOn f I) (hg : ContinuousOn g J)
    (h0 : ∀ η ∈ J, g η ≠ 0) (hy : ∀ x ∈ I, y x ∈ J) (hz : ∀ x ∈ I, z x ∈ J)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (h : y x₀ = z x₀)
    (hys : ∀ x ∈ I, HasDerivAt y (f x * g (y x)) x)
    (hzs : ∀ x ∈ I, HasDerivAt z (f x * g (z x)) x) :
    ∀ x ∈ I, y x = z x := by
  intro x hx
  have h1 := (separation hI hIo hJ hJo hf hg h0 hy hx₀).1 hys x hx
  have h2 := (separation hI hIo hJ hJo hf hg h0 hz hx₀).1 hzs x hx
  rw [← h, ← h1] at h2
  rcases inv_injective hJ hg h0 (hy x₀ hx₀) with hm | hm
  · exact (hm.injOn (hz x hx) (hy x hx) h2).symm
  · exact (hm.injOn (hz x hx) (hy x hx) (congrArg Neg.neg h2)).symm

/-- A solution exists as long as `∫ f` stays among the values of
`∫ dη / g η`. -/
theorem separation_exists {f g : ℝ → ℝ} {I J : Set ℝ}
    (hI : I.OrdConnected) (hIo : IsOpen I) (hJ : J.OrdConnected)
    (hJo : IsOpen J) (hf : ContinuousOn f I) (hg : ContinuousOn g J)
    (h0 : ∀ η ∈ J, g η ≠ 0) {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (hr : ∀ x ∈ I, ∃ u ∈ J, ∫ η in y₀..u, 1 / g η = ∫ ξ in x₀..x, f ξ) :
    ∃ y : ℝ → ℝ, y x₀ = y₀ ∧ (∀ x ∈ I, y x ∈ J) ∧
      ∀ x ∈ I, HasDerivAt y (f x * g (y x)) x := by
  have : ∀ x, ∃ u, x ∈ I →
      u ∈ J ∧ ∫ η in y₀..u, 1 / g η = ∫ ξ in x₀..x, f ξ := fun x => by
    by_cases hx : x ∈ I
    · obtain ⟨u, hu, h⟩ := hr x hx
      exact ⟨u, fun _ => ⟨hu, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose y hy using this
  have h1 : y x₀ = y₀ := by
    have h2 := (hy x₀ hx₀).2
    rw [intervalIntegral.integral_same] at h2
    have h3 : ∫ η in y₀..y₀, 1 / g η = 0 := intervalIntegral.integral_same
    rcases inv_injective hJ hg h0 hy₀ with hm | hm
    · exact hm.injOn (hy x₀ hx₀).1 hy₀ (h2.trans h3.symm)
    · exact hm.injOn (hy x₀ hx₀).1 hy₀
        (congrArg Neg.neg (h2.trans h3.symm))
  refine ⟨y, h1, fun x hx => (hy x hx).1, ?_⟩
  refine (separation hI hIo hJ hJo hf hg h0 (fun x hx => (hy x hx).1)
    hx₀).2 fun x hx => ?_
  rw [h1]
  exact (hy x hx).2

/-- **Cooling and decay.** All solutions of `y′ = -k (y - A)` on the line:
the difference to `A` shrinks like `exp (-k t)`. The constant solution
`y = A` is among them. -/
theorem cooling {k A : ℝ} {y : ℝ → ℝ} :
    (∀ t, HasDerivAt y (-(k * (y t - A))) t) ↔
      ∀ t, y t = A + (y 0 - A) * exp (-(k * t)) := by
  have hexp : ∀ c t : ℝ, HasDerivAt (fun t => exp (c * t))
      (exp (c * t) * c) t := fun c t => by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  constructor
  · intro h
    have h1 : ∀ t, HasDerivAt (fun t => (y t - A) * exp (k * t)) 0 t := by
      intro t
      have := ((h t).sub_const A).fun_mul (hexp k t)
      convert this using 1
      ring
    intro t
    have h2 := is_const_of_deriv_eq_zero
      (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h2
    rw [← h2, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  · intro h t
    have h1 : y = fun t => A + (y 0 - A) * exp (-k * t) := by
      funext t; rw [h t, neg_mul]
    have h2 := ((hexp (-k) t).const_mul (y 0 - A)).const_add A
    rw [h1]
    convert h2 using 1
    ring

/-- The cup of coffee: from `90` to `70` degrees in `10` minutes in a room of
`20` degrees. Every ten minutes the excess is multiplied by `5 / 7`; after
`30` minutes it is `1250 / 49`, after `40` minutes `6250 / 343`, and the
coffee has `40` degrees exactly after `10 ln 3.5 / ln 1.4` minutes. -/
theorem coffee {k : ℝ} {y : ℝ → ℝ} (h0 : y 0 = 90) (h10 : y 10 = 70)
    (h : ∀ t, HasDerivAt y (-(k * (y t - 20))) t) :
    k = Real.log (7 / 5) / 10 ∧ (∀ t, y (t + 10) - 20 = 5 / 7 * (y t - 20)) ∧
    (y 30 - 20 = 1250 / 49 ∧ y 40 - 20 = 6250 / 343) ∧
    ∀ t, y t = 40 ↔ t = 10 * Real.log (7 / 2) / Real.log (7 / 5) := by
  have hs := cooling.1 h
  rw [h0] at hs
  have h1 := hs 10
  rw [h10] at h1
  have h2 : exp (-(k * 10)) = 5 / 7 := by linarith
  have h3 : -(k * 10) = Real.log (5 / 7) := by rw [← h2, Real.log_exp]
  have h4 : Real.log (5 / 7) = -Real.log (7 / 5) := by
    rw [← Real.log_inv]; norm_num
  have h5 : 0 < Real.log (7 / 5) := Real.log_pos (by norm_num)
  have hk : k = Real.log (7 / 5) / 10 := by linarith
  have hstep : ∀ t, y (t + 10) - 20 = 5 / 7 * (y t - 20) := fun t => by
    rw [hs (t + 10), hs t,
      show -(k * (t + 10)) = -(k * t) + -(k * 10) by ring, Real.exp_add, h2]
    ring
  refine ⟨hk, hstep, ?_, fun t => ?_⟩
  · have h20 := hstep 10
    have h30 := hstep 20
    have h40 := hstep 30
    norm_num [h10] at h20
    rw [show (20 : ℝ) + 10 = 30 by norm_num, h20] at h30
    rw [show (30 : ℝ) + 10 = 40 by norm_num, h30] at h40
    constructor
    · rw [h30]; norm_num
    · rw [h40]; norm_num
  · rw [hs t]
    have h6 : (20 + (90 - 20) * exp (-(k * t)) = 40) ↔
        exp (-(k * t)) = 2 / 7 := by constructor <;> intro h <;> linarith
    rw [h6, ← Real.exp_log (by norm_num : (0 : ℝ) < 2 / 7),
      Real.exp_eq_exp, show (2 / 7 : ℝ) = (7 / 2)⁻¹ by norm_num,
      Real.log_inv, hk, eq_div_iff h5.ne']
    constructor <;> intro h <;> linarith

/-- The time of the last statement in numbers. -/
theorem coffee_time : 37.2 < 10 * Real.log (7 / 2) / Real.log (7 / 5) ∧
    10 * Real.log (7 / 2) / Real.log (7 / 5) < 37.25 := by
  have h5 : 0 < Real.log (7 / 5) := Real.log_pos (by norm_num)
  have key : ∀ m n : ℕ, (7 / 5 : ℝ) ^ m < (7 / 2) ^ n →
      m * Real.log (7 / 5) < n * Real.log (7 / 2) := fun m n h => by
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) h
  have key' : ∀ m n : ℕ, (7 / 2 : ℝ) ^ n < (7 / 5) ^ m →
      n * Real.log (7 / 2) < m * Real.log (7 / 5) := fun m n h => by
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) h
  have h1 := key 93 25 (by norm_num)
  have h2 := key' 149 40 (by norm_num)
  push_cast at h1 h2
  constructor
  · rw [lt_div_iff₀ h5]; linarith
  · rw [div_lt_iff₀ h5]; linarith

/-- **Circles.** A differentiable function without zeros on an open interval
solves `y′ = -x / y` exactly if `x² + y²` is constant. The slope `-x / y` is
perpendicular to the radius `(x, y)`. -/
theorem circles {y y' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hIo : IsOpen I) (hd : ∀ x ∈ I, HasDerivAt y (y' x) x)
    (h0 : ∀ x ∈ I, y x ≠ 0) :
    ((∀ x ∈ I, y' x = -x / y x) ↔ ∃ C, ∀ x ∈ I, x ^ 2 + y x ^ 2 = C) ∧
    ∀ a b : ℝ, b ≠ 0 → a * 1 + b * (-a / b) = 0 := by
  have h1 : ∀ x ∈ I, HasDerivAt (fun x => x ^ 2 + y x ^ 2)
      (2 * x + 2 * y x * y' x) x := fun x hx => by
    simpa using (hasDerivAt_pow 2 x).fun_add ((hd x hx).fun_pow 2)
  refine ⟨⟨fun h => ?_, ?_⟩, fun a b hb => by field_simp; ring⟩
  · have h2 : IsPrimitive (fun x => x ^ 2 + y x ^ 2) (fun _ => 0) I := by
      intro x hx
      have h3 := h1 x hx
      have h4 : 2 * x + 2 * y x * y' x = 0 := by
        rw [h x hx]
        have := h0 x hx
        field_simp
        ring
      rw [h4] at h3
      exact h3.hasDerivWithinAt
    obtain ⟨C, hC⟩ := (primitives_differ (F := fun _ => 0) hI
      fun x _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt).1 h2
    exact ⟨C, fun x hx => by rw [hC x hx, zero_add]⟩
  · rintro ⟨C, hC⟩ x hx
    have h2 : HasDerivAt (fun x => x ^ 2 + y x ^ 2) 0 x := by
      refine (hasDerivAt_const x C).congr_of_eventuallyEq ?_
      filter_upwards [hIo.mem_nhds hx] with t ht using hC t ht
    have h3 := (h1 x hx).unique h2
    rw [eq_div_iff (h0 x hx)]
    linarith

/-- For growth with a limit the left integral comes from partial fractions:
`1 / (η (1 - η)) = 1 / η + 1 / (1 - η)`, with the primitive
`ln (η / (1 - η))`. -/
theorem growth_fractions {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    1 / (η * (1 - η)) = 1 / η + 1 / (1 - η) ∧
    HasDerivAt (fun η => Real.log (η / (1 - η))) (1 / (η * (1 - η))) η := by
  have h2 : 1 - η ≠ 0 := by linarith
  have h3 := h0.ne'
  refine ⟨by field_simp; ring, ?_⟩
  have := ((hasDerivAt_id' η).fun_div ((hasDerivAt_id' η).const_sub 1)
    h2).log (div_ne_zero h3 h2)
  convert this using 1
  field_simp
  ring

/-- **Growth with a limit.** For `c > 0` the function `1 / (1 + c exp (-t))`
solves `y′ = y (1 - y)`, stays between `0` and `1`, tends to `1`, and takes
the value `1 / 2` at `t = ln c`. -/
theorem growth {c : ℝ} (hc : 0 < c) :
    let y : ℝ → ℝ := fun t => 1 / (1 + c * exp (-t))
    (∀ t, HasDerivAt y (y t * (1 - y t)) t) ∧ (∀ t, 0 < y t ∧ y t < 1) ∧
    y 0 = 1 / (1 + c) ∧ Tendsto y atTop (𝓝 1) ∧ y (Real.log c) = 1 / 2 := by
  intro y
  have hp : ∀ t : ℝ, 0 < 1 + c * exp (-t) := fun t => by positivity
  refine ⟨fun t => ?_, fun t => ⟨by have := hp t; positivity, ?_⟩,
    by simp [y], ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => 1 + c * exp (-t)) (c * -exp (-t))
        t := by
      have := ((hasDerivAt_neg t).exp.const_mul c).const_add 1
      convert this using 1
      ring
    have h2 := h1.fun_inv (hp t).ne'
    have h3 := (hp t).ne'
    convert h2 using 1
    · ext t; simp only [y, one_div]
    · simp only [y]
      field_simp
      ring
  · have : 0 < c * exp (-t) := by positivity
    simp only [y]
    rw [div_lt_one (hp t)]
    linarith
  · have h1 : Tendsto (fun t : ℝ => 1 / (1 + c * exp (-t))) atTop
        (𝓝 (1 / (1 + c * 0))) :=
      tendsto_const_nhds.div ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
        c).const_add 1) (by norm_num)
    rwa [mul_zero, add_zero, div_one] at h1
  · simp only [y]
    rw [Real.exp_neg, Real.exp_log hc, mul_inv_cancel₀ hc.ne']
    norm_num

/-- **There are no other solutions between `0` and `1`**: every solution of
`y′ = y (1 - y)` with values there is `1 / (1 + c exp (-t))` with a constant
`c > 0`. From `y 0 = 1 / 10` follows `c = 9`, and the value `1 / 2` is taken
exactly at `t = ln 9 = 2.197`. -/
theorem growth_unique {y : ℝ → ℝ} (h : ∀ t, HasDerivAt y (y t * (1 - y t)) t)
    (h01 : ∀ t, 0 < y t ∧ y t < 1) :
    (∃ c > 0, ∀ t, y t = 1 / (1 + c * exp (-t))) ∧
    (y 0 = 1 / 10 → (∀ t, y t = 1 / (1 + 9 * exp (-t))) ∧
      ∀ t, y t = 1 / 2 ↔ t = Real.log 9) ∧
    2.1972 < Real.log 9 ∧ Real.log 9 < 2.1973 := by
  have key : ∀ c > 0, y 0 = 1 / (1 + c) →
      ∀ t, y t = 1 / (1 + c * exp (-t)) := by
    intro c hc h0 t
    obtain ⟨h1, h2, h3, -, -⟩ := growth hc
    exact separation_unique (f := fun _ => 1)
      (g := fun η => η * (1 - η)) (z := fun t => 1 / (1 + c * exp (-t)))
      ordConnected_univ isOpen_univ (J := Ioo 0 1) ordConnected_Ioo
      isOpen_Ioo continuousOn_const (by fun_prop)
      (fun η hη => mul_ne_zero hη.1.ne' (by linarith [hη.2]))
      (fun t _ => h01 t) (fun t _ => h2 t) (mem_univ 0)
      (by rw [h0]; exact h3.symm) (fun t _ => by simpa using h t)
      (fun t _ => by simpa using h1 t) t (mem_univ t)
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  refine ⟨⟨(1 - y 0) / y 0, div_pos (by linarith [(h01 0).2]) (h01 0).1,
    key _ (div_pos (by linarith [(h01 0).2]) (h01 0).1) ?_⟩, fun h0 => ?_,
    by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9]⟩
  · have := (h01 0).1.ne'
    field_simp
    ring
  · have h1 := key 9 (by norm_num) (by rw [h0]; norm_num)
    refine ⟨h1, fun t => ?_⟩
    have hp : 0 < 1 + 9 * exp (-t) := by positivity
    rw [h1 t, div_eq_div_iff hp.ne' two_ne_zero]
    constructor
    · intro h4
      have h5 : exp (-t) = 9⁻¹ := by linarith
      have h6 := congrArg Real.log h5
      rw [Real.log_exp, Real.log_inv] at h6
      linarith
    · intro h4
      rw [h4, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num

/-- **The first warning**: where `g c = 0`, the constant `c` is a solution of
`y′ = f x · g y`, and the division by `g y` loses it. For growth with a limit
these are `0` and `1`. -/
theorem constant_solutions {f g : ℝ → ℝ} {c : ℝ} (hc : g c = 0) :
    (∀ x, HasDerivAt (fun _ => c) (f x * g c) x) ∧
    ∀ c : ℝ, c * (1 - c) = 0 ↔ c = 0 ∨ c = 1 := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · rw [hc, mul_zero]
    exact hasDerivAt_const x c
  · rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- **The second warning**: `y′ = 2 √|y|` has infinitely many solutions with
`y 0 = 0`. For every `c ≥ 0` the function that is `0` up to `c` and
`(x - c)²` after it is one of them; the constant `0` is another. -/
theorem many_solutions :
    let y : ℝ → ℝ → ℝ := fun c x => if x ≤ c then 0 else (x - c) ^ 2
    (∀ c ≥ 0, y c 0 = 0 ∧ ∀ x, HasDerivAt (y c) (2 * √|y c x|) x) ∧
    (∀ c c', y c = y c' → c = c') ∧
    ∀ x : ℝ, HasDerivAt (fun _ => (0 : ℝ)) (2 * √|0|) x := by
  intro y
  have hy : ∀ c, y c = fun x => max (x - c) 0 ^ 2 := by
    intro c
    funext x
    simp only [y]
    split_ifs with h
    · rw [max_eq_right (by linarith)]; norm_num
    · rw [max_eq_left (by linarith)]
  refine ⟨fun c hc => ⟨by simp [y, hc], fun x => ?_⟩, fun c c' h => ?_,
    fun x => by simpa using hasDerivAt_const x (0 : ℝ)⟩
  · have hv : 2 * √|y c x| = 2 * max (x - c) 0 := by
      rw [hy, abs_of_nonneg (by positivity),
        Real.sqrt_sq (le_max_right _ _)]
    rw [hv]
    rcases lt_trichotomy x c with hx | rfl | hx
    · rw [max_eq_right (by linarith), mul_zero]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with t ht
      have ht' : t < c := ht
      simp [y, ht'.le]
    · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO,
        Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds x hε] with t ht
      have ht' : |t - x| < ε := by rwa [← Real.dist_eq]
      have h1 : y x x = 0 := by simp [y]
      have h2 : |max (t - x) 0| ≤ |t - x| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
      rw [h1, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, hy, abs_pow]
      nlinarith [abs_nonneg (max (t - x) 0), abs_nonneg (t - x)]
    · rw [max_eq_left (by linarith)]
      have h1 : HasDerivAt (fun x => (x - c) ^ 2) (2 * (x - c)) x := by
        simpa using ((hasDerivAt_id x).sub_const c).fun_pow 2
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have ht' : c < t := ht
      simp [y, not_le.2 ht']
  · by_contra hne
    wlog hlt : c < c' generalizing c c'
    · exact this c' c h.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have := congrFun h c'
    simp only [y, le_refl, ite_true, not_le.2 hlt, ite_false] at this
    have h2 : c' - c ≠ 0 := by linarith
    exact h2 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **Why**: the time to go from the height `0` to the height `h` is an
integral of the second kind. For `y′ = 2 √y` it has the value `√h`, so the
solution can leave `0`; for `y′ = y` it has none. -/
theorem time_to_leave {h : ℝ} (hh : 0 < h) :
    HasSecondKind (fun η => 1 / (2 * √η)) 0 h (√h) ∧
    ¬∃ I, HasSecondKind (fun η => 1 / η) 0 h I := by
  have hc1 : ContinuousOn (fun η : ℝ => 1 / (2 * √η)) (Ioc 0 h) := by
    simp only [one_div]
    have h1 : ContinuousOn (fun η : ℝ => 2 * √η) (Ioc 0 h) := by fun_prop
    refine h1.inv₀ fun η hη => ?_
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hη.1).ne'
  have hc2 : ContinuousOn (fun η : ℝ => 1 / η) (Ioc 0 h) := by
    simp only [one_div]
    exact continuousOn_inv₀.mono fun η hη => hη.1.ne'
  constructor
  · rw [second_kind_iff hh hc1]
    have h0 : Tendsto (fun c : ℝ => √c) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.sqrt_zero] at this
    have h1 := h0.const_sub (√h)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hh] with c hc
    exact (newton_leibniz_continuous (F := fun η => √η)
      (f := fun η => 1 / (2 * √η)) hc.2 (by fun_prop)
      (fun η hη => Real.hasDerivAt_sqrt (hc.1.trans hη.1).ne')
      (hc1.mono fun η hη => ⟨hc.1.trans_le hη.1, hη.2⟩)).symm
  · rintro ⟨I, hI⟩
    rw [second_kind_iff hh hc2] at hI
    refine not_tendsto_atTop_of_tendsto_nhds hI ?_
    have h1 : Tendsto (fun c => -Real.log c + Real.log h) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hh] with c hc
    simp only [one_div]
    rw [integral_inv_of_pos hc.1 hh, Real.log_div hh.ne' hc.1.ne']
    ring

/-! ## The exercises -/

/-- Exercise: `∫ x sin x dx` over `[0, π]` is `π`. -/
theorem ex_parts : ∫ x in (0 : ℝ)..π, x * sin x = π := by
  have h : ∀ x : ℝ,
      HasDerivAt (fun x => sin x - x * cos x) (x * sin x) x := by
    intro x
    have := (Real.hasDerivAt_sin x).fun_sub
      ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x))
    simp only [id] at this
    convert this using 1
    ring
  rw [newton_leibniz_continuous Real.pi_pos.le (by fun_prop)
    (fun x _ => h x) (by fun_prop)]
  simp

/-- Exercise: `∫ dx / (5 + 4 cos x)` over a full turn is `2 π / 3`. -/
theorem ex_cos : ∫ x in (0 : ℝ)..2 * π, 1 / (5 + 4 * cos x) = 2 * π / 3 := by
  rw [cos_integral (a := 5) (b := 4) (by norm_num),
    show (5 : ℝ) ^ 2 - 4 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exercise: the integral of `1 / (x ^ p (1 + x))` over `(0, ∞)`, cut at
`1`, has a value exactly for `0 < p < 1`. -/
theorem ex_both_ends (p : ℝ) :
    ((∃ I, HasSecondKind (fun x => 1 / (x ^ p * (1 + x))) 0 1 I) ∧
      ∃ K, HasFirstKind (fun x => 1 / (x ^ p * (1 + x))) 1 K) ↔
    0 < p ∧ p < 1 := by
  set f : ℝ → ℝ := fun x => 1 / (x ^ p * (1 + x)) with hf
  have hf1 : ∀ x : ℝ, 0 < x → f x = x ^ (-p) / (1 + x) := fun x hx => by
    simp only [hf]
    rw [Real.rpow_neg hx.le]
    have := (Real.rpow_pos_of_pos hx p).ne'
    field_simp
  have hf2 : ∀ x : ℝ, 0 < x → f x = x ^ (-(p + 1)) * (x / (1 + x)) :=
    fun x hx => by
      rw [hf1 x hx, neg_add, Real.rpow_add hx, Real.rpow_neg_one]
      field_simp
  have hcont : ∀ s : Set ℝ, (∀ x ∈ s, 0 < x) → ContinuousOn f s := by
    intro s hs
    have h1 : ContinuousOn (fun x : ℝ => 1 + x) s := by fun_prop
    have h2 : ContinuousOn (fun x : ℝ => x ^ p * (1 + x)) s :=
      (cont_rpow_Ioi p hs).mul h1
    exact contOn_inv h2 fun x hx => mul_ne_zero
      (Real.rpow_pos_of_pos (hs x hx) p).ne' (by linarith [hs x hx])
  have c1 : ContinuousOn f (Ioc 0 1) := hcont _ fun x hx => hx.1
  have c2 : ContinuousOn f (Ici 1) :=
    hcont _ fun x hx => one_pos.trans_le hx
  have d1 : ContinuousOn (fun x : ℝ => x ^ (-p)) (Ioc 0 1) :=
    cont_rpow_Ioi _ fun x hx => hx.1
  have d2 : ContinuousOn (fun x : ℝ => x ^ (-(p + 1))) (Ici 1) :=
    cont_rpow_Ioi _ fun x hx => one_pos.trans_le hx
  constructor
  · rintro ⟨⟨I, hI⟩, ⟨K, hK⟩⟩
    constructor
    · by_contra hp
      have h1 := (improper_linear (b := 1) 2 0).1 c2 c2 hK hK
      obtain ⟨M, -, hM⟩ := (comparison (b := 1)).1 d2 (cont_lin c2 c2 2 0)
        (fun x hx => by
          have h0 : 0 < x := one_pos.trans_le hx
          have h2 := Real.rpow_pos_of_pos h0 (-(p + 1))
          refine ⟨h2.le, ?_⟩
          have h3 : 1 / 2 ≤ x / (1 + x) := by
            rw [div_le_div_iff₀ two_pos (by linarith)]
            have : 1 ≤ x := hx
            linarith
          rw [hf2 x h0]
          nlinarith) h1
      exact (tail_power (p + 1)).2.1 (by linarith) ⟨M, hM⟩
    · by_contra hp
      have h1 := (improper_linear 2 0).2 one_pos c1 c1 hI hI
      obtain ⟨M, -, hM⟩ := comparison.2 one_pos d1 (cont_lin c1 c1 2 0)
        (fun x hx => by
          have h2 := Real.rpow_pos_of_pos hx.1 (-p)
          refine ⟨h2.le, ?_⟩
          have h3 : x ^ (-p) / 2 ≤ f x := by
            rw [hf1 x hx.1]
            exact div_le_div_of_nonneg_left h2.le (by linarith [hx.1])
              (by linarith [hx.2])
          linarith) h1
      exact (pole_power p).2 (not_lt.1 hp) ⟨M, hM⟩
  · rintro ⟨h0, h1⟩
    constructor
    · obtain ⟨I, -, hI⟩ := comparison.2 one_pos c1 d1 (fun x hx => by
        have h2 := Real.rpow_pos_of_pos hx.1 (-p)
        rw [hf1 x hx.1]
        have h3 : 0 < 1 + x := by linarith [hx.1]
        exact ⟨by positivity, div_le_self h2.le (by linarith [hx.1])⟩)
        ((pole_power p).1 h1)
      exact ⟨I, hI⟩
    · obtain ⟨K, -, hK⟩ := (comparison (b := 1)).1 c2 d2 (fun x hx => by
        have h3 : 0 < x := one_pos.trans_le hx
        have h2 := Real.rpow_pos_of_pos h3 (-(p + 1))
        rw [hf2 x h3]
        exact ⟨by positivity, mul_le_of_le_one_right h2.le
          ((div_le_one (by linarith)).2 (by linarith))⟩)
        ((tail_power (p + 1)).1 (by linarith))
      exact ⟨K, hK⟩

/-- Exercise: the cardioid `r = 1 + cos φ` has the area `3 π / 2` and the
length `8`, first as integrals, then as the area of the region and as the
least upper bound of the inscribed polygons. -/
theorem ex_cardioid :
    1 / 2 * ∫ φ in (0 : ℝ)..2 * π, (1 + cos φ) ^ 2 = 3 * π / 2 ∧
    ∫ φ in (0 : ℝ)..2 * π, √((1 + cos φ) ^ 2 + (-sin φ) ^ 2) = 8 ∧
    volume {z : ℂ | ∃ φ ∈ Icc 0 (2 * π), ∃ r ∈ Icc 0 (1 + cos φ),
      z = r * (cos φ + sin φ * Complex.I)} = ENNReal.ofReal (3 * π / 2) ∧
    arcLength (fun φ : ℝ => ((1 + cos φ : ℝ) *
      (cos φ + sin φ * Complex.I) : ℂ)) 0 (2 * π) = 8 := by
  have hA : 1 / 2 * ∫ φ in (0 : ℝ)..2 * π, (1 + cos φ) ^ 2 =
      3 * π / 2 := by
    have h : ∀ φ : ℝ, HasDerivAt
        (fun φ => 3 / 2 * φ + 2 * sin φ + sin φ * cos φ / 2)
        ((1 + cos φ) ^ 2) φ := by
      intro φ
      have h1 := (((hasDerivAt_id' φ).const_mul (3 / 2)).fun_add
        ((Real.hasDerivAt_sin φ).const_mul 2)).fun_add
        (((Real.hasDerivAt_sin φ).fun_mul (Real.hasDerivAt_cos φ)).div_const
          2)
      convert h1 using 1
      linear_combination (1 / 2) * Real.sin_sq_add_cos_sq φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => h φ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have hL : ∫ φ in (0 : ℝ)..2 * π, √((1 + cos φ) ^ 2 + (-sin φ) ^ 2) =
      8 := by
    have h1 : ∀ φ : ℝ, √((1 + cos φ) ^ 2 + (-sin φ) ^ 2) =
        2 * |cos (φ / 2)| := by
      intro φ
      have h2 : cos φ = 2 * cos (φ / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      have h3 : (1 + cos φ) ^ 2 + (-sin φ) ^ 2 = (2 * cos (φ / 2)) ^ 2 := by
        have h4 := Real.sin_sq_add_cos_sq φ
        have h5 : (1 + cos φ) ^ 2 + (-sin φ) ^ 2 = 2 + 2 * cos φ := by
          linear_combination h4
        rw [h5, h2]
        ring
      rw [h3, Real.sqrt_sq_eq_abs, abs_mul, abs_two]
    simp only [h1]
    have hc : Continuous fun φ : ℝ => 2 * |cos (φ / 2)| := by fun_prop
    have hd : ∀ φ : ℝ, HasDerivAt (fun φ => 4 * sin (φ / 2))
        (2 * cos (φ / 2)) φ := by
      intro φ
      have := (((hasDerivAt_id' φ).div_const 2).sin).const_mul 4
      convert this using 1
      ring
    have hπ := Real.pi_pos
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π)),
      newton_leibniz_continuous (F := fun φ => 4 * sin (φ / 2)) hπ.le
        (by fun_prop) (fun φ hφ => by
          rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)]
          exact hd φ) hc.continuousOn,
      newton_leibniz_continuous (F := fun φ => -(4 * sin (φ / 2)))
        (by linarith) (by fun_prop) (fun φ hφ => by
          rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le
            (by linarith [hφ.1]) (by linarith [hφ.2])), mul_neg]
          exact (hd φ).fun_neg) hc.continuousOn]
    have h2 : 2 * π / 2 = π := by ring
    simp only [h2, zero_div, Real.sin_zero, Real.sin_pi,
      Real.sin_pi_div_two]
    norm_num
  refine ⟨hA, hL, ?_, ?_⟩
  · rw [area_polar (ρ := fun φ => 1 + cos φ) Real.two_pi_pos.le
      (by linarith) (by fun_prop)
      fun φ _ => by linarith [Real.neg_one_le_cos φ], hA]
  · rw [polar_length (ρ := fun φ => 1 + cos φ) (ρ' := fun φ => -sin φ)
      Real.two_pi_pos.le (fun φ _ => (Real.hasDerivAt_cos φ).const_add 1)
      (by fun_prop), hL]
    norm_num

/-- Exercise: the solution of `y′ = 2 x y`, `y 0 = 1`, is `exp (x²)`, and
there is no other. -/
theorem ex_square_ode {y : ℝ → ℝ} :
    ((∀ x, HasDerivAt y (2 * x * y x) x) ∧ y 0 = 1) ↔
      ∀ x, y x = exp (x ^ 2) := by
  have he : ∀ x : ℝ, HasDerivAt (fun x => exp (x ^ 2))
      (exp (x ^ 2) * (2 * x)) x := fun x => by
    simpa using (hasDerivAt_pow 2 x).exp
  have he' : ∀ x : ℝ, HasDerivAt (fun x => exp (-x ^ 2))
      (exp (-x ^ 2) * -(2 * x)) x := fun x => by
    simpa using (hasDerivAt_pow 2 x).fun_neg.exp
  constructor
  · rintro ⟨h, h0⟩ x
    have h1 : ∀ x, HasDerivAt (fun x => y x * exp (-x ^ 2)) 0 x := by
      intro x
      have := (h x).fun_mul (he' x)
      convert this using 1
      ring
    have h2 := is_const_of_deriv_eq_zero
      (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) x 0
    simp only [h0] at h2
    rw [Real.exp_neg, mul_inv_eq_iff_eq_mul₀ (Real.exp_pos _).ne'] at h2
    rw [h2]
    norm_num
  · intro h
    have h1 : y = fun x => exp (x ^ 2) := funext h
    refine ⟨fun x => ?_, by rw [h]; norm_num⟩
    rw [h x, h1]
    convert he x using 1
    ring

/-- Exercise: the region under `y = 1 / x`, `x ≥ 1`, turned about the axis,
has the volume `π`, but the region itself has no finite area. -/
theorem ex_horn : HasFirstKind (fun x => π * (1 / x) ^ 2) 1 π ∧
    ¬∃ I, HasFirstKind (fun x : ℝ => 1 / x) 1 I := by
  have hc : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Ici 1) :=
    cont_inv_sq fun x hx => (one_pos.trans_le hx).ne'
  constructor
  · have h := (improper_linear (b := 1) π 0).1 hc hc five_examples.2.2.1
      five_examples.2.2.1
    convert h using 2 with x
    · rw [one_div_pow]; ring
    · ring
  · have h := (tail_power 1).2.1 le_rfl
    simp only [Real.rpow_neg_one] at h
    simpa only [one_div] using h

end IntroIntegral
