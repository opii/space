/-
Multiple Integrals and Change of Variables
(lesson `multiple_integrals_change_of_variables`).

* Slices: a continuous function has a double integral over a box, the limit
  of the sums over all fine grids (`box_continuous`, `box_unique`); Fubini's
  theorem for an integrable function (`fubini`, `fubini_region`), Tonelli's
  criterion (`tonelli`), an integral that is possible in one order only
  (`one_order_only`), and `(x² - y²)/(x² + y²)²`, whose two orders give `π/4`
  and `-π/4` (`two_orders_differ`, `two_orders_reason`).
* Change of variables with `|det|` (`change_of_variables`), an example with a
  linear map (`diamond_example`), and its speed. Every continuously
  differentiable field `v` on `ℝⁿ` with Lipschitz's condition has a flow
  (`flow_exists`), and the volume of a set that is moved by the flow changes
  at the rate `∫ div v` over the moved set (`flow_volume`). A flow keeps all
  volumes exactly when `div v = 0` (`flow_keeps_volume`), as in mechanics
  (`liouville`).
* Polar, cylindrical and spherical coordinates, with the factors `r`, `r`,
  `r² sin θ` (`polar_integral`, `cylinder_integral`, `spherical_integral`),
  and bodies: paraboloid, ball, cone, cap, sector, ellipsoid.
* Three promises of the lesson on shortcuts: the Gaussian integral by polar
  coordinates (`gauss_polar`), `Β(p, q) = Γ(p) Γ(q)/Γ(p + q)` by the variables
  sum and share (`sum_share`, `gamma_product`), and shells in every dimension
  (`shells`).
* Mass: the centre is kept by every motion that keeps the body
  (`centre_motion`), moments of inertia (`ball_inertia`, `disc_inertia`,
  `cylinder_inertia`), parallel axes for every distribution of mass
  (`parallel_axes`), and a race down a slope (`rolling_speed`,
  `rolling_race`).
* Newton's theorem for a density that depends on the distance from the centre
  only (`newton_theorem`, `newton_split`), the strength of gravity
  (`gravity_below`), the shell (`shell_potential`, `shell_force`), the
  homogeneous ball, and a tunnel through the Earth (`tunnel_motion`,
  `tunnel_time`).
* The answers of the six exercises (`ex_…`).

The plane is `ℝ × ℝ`, the space `ℝ × ℝ × ℝ`, and `ℝⁿ` is `Fin n → ℝ`. An
integral over `(0, ∞)` is written over `Set.Ioi 0`. In Lean an integral that
does not converge has the value `0`; therefore the theorems say where the
integrals converge. Decimals are enclosed between two bounds.
-/
import SpaceLean.IntroMatrices
import SpaceLean.IntroIntegral
import SpaceLean.IntroGamma

namespace IntroMultiple

open Real Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Manifold

/-! ## 1. Slices in two directions -/

/-- A grid on the box `[a, b] × [c, d]`: a cut `x 0 = a ≤ … ≤ x m = b` of one
side, a cut `y 0 = c ≤ … ≤ y n = d` of the other, and in every cell
`[x i, x (i + 1)] × [y j, y (j + 1)]` a chosen point `ξ i j`. -/
structure IsGrid (a b c d : ℝ) (m n : ℕ) (x y : ℕ → ℝ) (ξ : ℕ → ℕ → ℝ × ℝ) :
    Prop where
  first_x : x 0 = a
  last_x : x m = b
  first_y : y 0 = c
  last_y : y n = d
  step_x : ∀ i < m, x i ≤ x (i + 1)
  step_y : ∀ j < n, y j ≤ y (j + 1)
  inside : ∀ i < m, ∀ j < n,
    ξ i j ∈ Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1))

/-- The sum over the cells: height at the chosen point times the area. -/
def gridSum (f : ℝ × ℝ → ℝ) (m n : ℕ) (x y : ℕ → ℝ) (ξ : ℕ → ℕ → ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    f (ξ i j) * ((x (i + 1) - x i) * (y (j + 1) - y j))

/-- The number `I` is the double integral of `f` over `[a, b] × [c, d]`: the
sums come as close to `I` as one likes for all grids with small cells, however
the points in the cells are chosen. -/
def HasDouble (f : ℝ × ℝ → ℝ) (a b c d I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ m n x y ξ, IsGrid a b c d m n x y ξ →
    (∀ i < m, x (i + 1) - x i < δ) → (∀ j < n, y (j + 1) - y j < δ) →
      |gridSum f m n x y ξ - I| < ε

private lemma chain_le {x : ℕ → ℝ} {m : ℕ} (h : ∀ i < m, x i ≤ x (i + 1)) :
    ∀ k ≤ m, ∀ j ≤ k, x j ≤ x k := by
  intro k
  induction k with
  | zero => intro _ j hj; rw [Nat.le_zero.1 hj]
  | succ k ih =>
    intro hk j hj
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · exact (ih (by omega) j (by omega)).trans (h k (by omega))
    · rw [le_antisymm hj h']

/-- The cut of `[a, b]` into `n` equal pieces. -/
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

/-- **Fubini's theorem on a box.** If `f` is integrable over the box (for
example continuous), then both iterated integrals are the double integral.
The inner integral exists for almost every `x` (almost every `y`), that is,
outside a set of length `0`. -/
theorem fubini {f : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : IntegrableOn f (Icc a b ×ˢ Icc c d)) :
    (∫ p in Icc a b ×ˢ Icc c d, f p) = (∫ x in a..b, ∫ y in c..d, f (x, y)) ∧
    (∫ p in Icc a b ×ˢ Icc c d, f p) =
      ∫ y in c..d, ∫ x in a..b, f (x, y) ∧
    (∀ᵐ x ∂volume.restrict (Icc a b),
      IntegrableOn (fun y => f (x, y)) (Icc c d)) ∧
    ∀ᵐ y ∂volume.restrict (Icc c d),
      IntegrableOn (fun x => f (x, y)) (Icc a b) := by
  have h1 : ∫ p in Icc a b ×ˢ Icc c d, f p =
      ∫ x in a..b, ∫ y in c..d, f (x, y) := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by
      rwa [Measure.volume_eq_prod] at hf),
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  refine ⟨h1, ?_, ?_⟩
  swap
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
    exact ⟨hf.prod_right_ae, hf.prod_left_ae⟩
  have hs : IntegrableOn (fun q : ℝ × ℝ => f (q.2, q.1))
      (Icc c d ×ˢ Icc a b) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf ⊢
    exact hf.swap
  have h2 : ∫ p in Icc a b ×ˢ Icc c d, f p =
      ∫ q in Icc c d ×ˢ Icc a b, f (q.2, q.1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, ← integral_prod_swap]
    rfl
  rw [h2, Measure.volume_eq_prod, setIntegral_prod _ (by
      rwa [Measure.volume_eq_prod] at hs),
      intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

private lemma inner_integrable {f : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hf : IntegrableOn f (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x => ∫ y in c..d, f (x, y)) volume a b ∧
    IntervalIntegrable (fun y => ∫ x in a..b, f (x, y)) volume c d := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine hf.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    refine hf.integral_prod_right.congr (ae_of_all _ fun y => ?_)
    simp only
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

private lemma area_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Icc a b ×ˢ Icc c d) = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le hab,
    Real.volume_real_Icc_of_le hcd]

/-- **A continuous function has a double integral** over a box, and it is the
integral of Mathlib, which is Lebesgue's. -/
theorem box_continuous {f : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    HasDouble f a b c d (∫ p in Icc a b ×ˢ Icc c d, f p) := by
  intro ε hε
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hA : 0 ≤ (b - a) * (d - c) :=
    mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hcd)
  have hη : 0 < ε / ((b - a) * (d - c) + 1) := by positivity
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf) _ hη
  refine ⟨δ, hδ, fun m n x y ξ hg hsx hsy => ?_⟩
  have hmx := chain_le hg.step_x
  have hmy := chain_le hg.step_y
  have hx : ∀ i ≤ m, x i ∈ Icc a b := fun i hi =>
    ⟨hg.first_x ▸ hmx i hi 0 (Nat.zero_le _), hg.last_x ▸ hmx m le_rfl i hi⟩
  have hy : ∀ j ≤ n, y j ∈ Icc c d := fun j hj =>
    ⟨hg.first_y ▸ hmy j hj 0 (Nat.zero_le _), hg.last_y ▸ hmy n le_rfl j hj⟩
  have hsubx : ∀ i < m, Icc (x i) (x (i + 1)) ⊆ Icc a b := fun i hi =>
    Icc_subset_Icc (hx i hi.le).1 (hx (i + 1) hi).2
  have hsuby : ∀ j < n, Icc (y j) (y (j + 1)) ⊆ Icc c d := fun j hj =>
    Icc_subset_Icc (hy j hj.le).1 (hy (j + 1) hj).2
  have hint : IntegrableOn f (Icc a b ×ˢ Icc c d) :=
    hf.integrableOn_compact hK
  have hcell : ∀ i < m, ∀ j < n, IntegrableOn f
      (Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1))) := fun i hi j hj =>
    hint.mono_set (prod_mono (hsubx i hi) (hsuby j hj))
  -- the integral over the box is the sum of the integrals over the cells
  have hsum : ∫ p in Icc a b ×ˢ Icc c d, f p =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        ∫ p in Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1)), f p := by
    have hstrip : ∀ i < m, IntegrableOn f
        (Icc (x i) (x (i + 1)) ×ˢ Icc c d) := fun i hi =>
      hint.mono_set (prod_mono (hsubx i hi) Subset.rfl)
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := x)
      (n := m) (f := fun s => ∫ t in c..d, f (s, t)) fun i hi =>
        (inner_integrable (hg.step_x i hi) hcd (hstrip i hi)).1
    rw [hg.first_x, hg.last_x] at h1
    rw [(fubini hab hcd hint).1, ← h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := y)
      (n := n) (f := fun t => ∫ s in x i..x (i + 1), f (s, t)) fun j hj =>
        (inner_integrable (hg.step_x i hi) (hg.step_y j hj)
          (hcell i hi j hj)).2
    rw [hg.first_y, hg.last_y] at h2
    rw [← (fubini (hg.step_x i hi) hcd (hstrip i hi)).1,
      (fubini (hg.step_x i hi) hcd (hstrip i hi)).2.1, ← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [(fubini (hg.step_x i hi) (hg.step_y j hj) (hcell i hi j hj)).2.1]
  have hpiece : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
      |f (ξ i j) * ((x (i + 1) - x i) * (y (j + 1) - y j)) -
        ∫ p in Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1)), f p| ≤
      ε / ((b - a) * (d - c) + 1) *
        ((x (i + 1) - x i) * (y (j + 1) - y j)) := by
    intro i hi j hj
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have hv := area_rect (hg.step_x i hi) (hg.step_y j hj)
    have hc : volume (Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1))) < ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have h1 : f (ξ i j) * ((x (i + 1) - x i) * (y (j + 1) - y j)) -
        ∫ p in Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1)), f p =
        ∫ p in Icc (x i) (x (i + 1)) ×ˢ Icc (y j) (y (j + 1)),
          (f (ξ i j) - f p) := by
      rw [integral_sub (integrableOn_const hc.ne) (hcell i hi j hj),
        setIntegral_const, hv, smul_eq_mul, mul_comm]
    rw [h1, ← Real.norm_eq_abs, ← hv]
    refine norm_setIntegral_le_of_norm_le_const hc fun p hp => ?_
    have hξ := hg.inside i hi j hj
    have hd : dist (ξ i j) p < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · have := Real.dist_le_of_mem_Icc hξ.1 hp.1
        exact this.trans_lt (hsx i hi)
      · have := Real.dist_le_of_mem_Icc hξ.2 hp.2
        exact this.trans_lt (hsy j hj)
    have := H _ (prod_mono (hsubx i hi) (hsuby j hj) hξ) _
      (prod_mono (hsubx i hi) (hsuby j hj) hp) hd
    rw [Real.dist_eq] at this
    exact this.le
  have htot : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ((x (i + 1) - x i) * (y (j + 1) - y j)) = (b - a) * (d - c) := by
    rw [← Finset.sum_mul_sum, Finset.sum_range_sub, Finset.sum_range_sub,
      hg.first_x, hg.last_x, hg.first_y, hg.last_y]
  rw [gridSum, hsum, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (hpiece i hi)))
  simp only [← Finset.mul_sum] at h3 htot
  rw [htot] at h3
  refine h3.trans_lt ?_
  have h4 : 0 < (b - a) * (d - c) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ h4]
  nlinarith

/-- A function has at most one double integral over a box. -/
theorem box_unique {f : ℝ × ℝ → ℝ} {a b c d I J : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hI : HasDouble f a b c d I) (hJ : HasDouble f a b c d J) :
    I = J := by
  by_contra hne
  have hpos : 0 < |I - J| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    positivity
  obtain ⟨δ₁, h₁, H₁⟩ := hI _ hpos
  obtain ⟨δ₂, h₂, H₂⟩ := hJ _ hpos
  obtain ⟨m, hm, hsm⟩ := exists_fine a b (lt_min h₁ h₂)
  obtain ⟨n, hn, hsn⟩ := exists_fine c d (lt_min h₁ h₂)
  have hc : IsGrid a b c d m n (even a b m) (even c d n)
      fun i j => (even a b m i, even c d n j) :=
    ⟨by simp [even], even_last a b hm, by simp [even], even_last c d hn,
      fun i _ => even_le hab m i, fun j _ => even_le hcd n j,
      fun i _ j _ => ⟨⟨le_rfl, even_le hab m i⟩, ⟨le_rfl, even_le hcd n j⟩⟩⟩
  have e₁ := H₁ m n _ _ _ hc
    (fun k _ => by rw [even_step]; exact hsm.trans_le (min_le_left _ _))
    fun k _ => by rw [even_step]; exact hsn.trans_le (min_le_left _ _)
  have e₂ := H₂ m n _ _ _ hc
    (fun k _ => by rw [even_step]; exact hsm.trans_le (min_le_right _ _))
    fun k _ => by rw [even_step]; exact hsn.trans_le (min_le_right _ _)
  have h3 := abs_sub_le I (gridSum f m n (even a b m) (even c d n)
    fun i j => (even a b m i, even c d n j)) J
  rw [abs_sub_comm I (gridSum _ _ _ _ _ _)] at h3
  linarith

/-- **Tonelli's criterion.** If `f` is measurable and one iterated integral of
`|f|` over the box is finite, in either order, then `f` is integrable over the
box. -/
theorem tonelli {f : ℝ × ℝ → ℝ} (hf : Measurable f) {a b c d : ℝ}
    (h : ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ‖f (x, y)‖ₑ < ⊤ ∨
      ∫⁻ y in Icc c d, ∫⁻ x in Icc a b, ‖f (x, y)‖ₑ < ⊤) :
    IntegrableOn f (Icc a b ×ˢ Icc c d) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rcases h with h | h
  · rw [lintegral_prod _ hf.eNorm.aemeasurable]
    exact h
  · rw [lintegral_prod_symm _ hf.eNorm.aemeasurable]
    exact h

private lemma region_closed {g h : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)} := by
  have hs : IsClosed (Prod.fst ⁻¹' Icc a b : Set (ℝ × ℝ)) :=
    isClosed_Icc.preimage continuous_fst
  have h1 : ContinuousOn (fun q : ℝ × ℝ => g q.1) (Prod.fst ⁻¹' Icc a b) :=
    hg.comp continuousOn_fst fun q hq => hq
  have h2 : ContinuousOn (fun q : ℝ × ℝ => h q.1) (Prod.fst ⁻¹' Icc a b) :=
    hh.comp continuousOn_fst fun q hq => hq
  have h3 := (hs.isClosed_le h1 continuousOn_snd).inter
    (hs.isClosed_le continuousOn_snd h2)
  convert h3 using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc]
  tauto

private lemma region_compact {g h : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)} := by
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hg).bddBelow
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hh).bddAbove
  refine (isCompact_Icc.prod
    (isCompact_Icc (a := m) (b := M))).of_isClosed_subset
    (region_closed hg hh) fun p hp => ⟨hp.1, ?_⟩
  exact ⟨(hm ⟨p.1, hp.1, rfl⟩).trans hp.2.1,
    hp.2.2.trans (hM ⟨p.1, hp.1, rfl⟩)⟩

/-- **The integral over a region** `D` inside the box is the integral over the
box of the function that is `f` on `D` and `0` outside. -/
theorem region_by_zero {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {a b c d : ℝ}
    (hD : MeasurableSet D) (h : D ⊆ Icc a b ×ˢ Icc c d) :
    ∫ p in D, f p = ∫ p in Icc a b ×ˢ Icc c d, D.indicator f p := by
  rw [setIntegral_indicator hD, inter_eq_self_of_subset_right h]

/-- **Fubini's theorem on a region between two graphs.** Let `g ≤ h` be
continuous on `[a, b]` and let `f` be continuous on the region
`a ≤ x ≤ b`, `g x ≤ y ≤ h x`. Then the double integral is the iterated one:
first along the vertical segment from `g x` to `h x`, then over `x`. -/
theorem fubini_region {f : ℝ × ℝ → ℝ} {g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hgh : ∀ x ∈ Icc a b, g x ≤ h x) (hf : ContinuousOn f
      {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)}) :
    ∫ p in {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)}, f p =
      ∫ x in a..b, ∫ y in (g x)..(h x), f (x, y) := by
  set D := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)} with hD
  have hm : MeasurableSet D := (region_closed hg hh).measurableSet
  have hi : IntegrableOn f D :=
    hf.integrableOn_compact (region_compact hg hh)
  rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hm).2 hi),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (hgh x hx),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [indicator, hD, mem_ofPred_eq, hx, true_and]
  · rw [indicator_of_notMem hx]
    have : ∀ y, D.indicator f (x, y) = 0 := fun y =>
      indicator_of_notMem (fun h' : (x, y) ∈ D => hx h'.1) _
    simp only [this, integral_zero]

/-- **The other order**: the region `c ≤ y ≤ d`, `g y ≤ x ≤ h y`. -/
theorem fubini_region_swap {f : ℝ × ℝ → ℝ} {g h : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hg : ContinuousOn g (Icc c d))
    (hh : ContinuousOn h (Icc c d)) (hgh : ∀ y ∈ Icc c d, g y ≤ h y)
    (hf : ContinuousOn f {p | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (g p.2) (h p.2)}) :
    ∫ p in {p : ℝ × ℝ | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (g p.2) (h p.2)}, f p =
      ∫ y in c..d, ∫ x in (g y)..(h y), f (x, y) := by
  have h1 := fubini_region (f := fun q => f (q.2, q.1)) hcd hg hh hgh
    (hf.comp (by fun_prop) fun q hq => hq)
  rw [← h1]
  have hp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  rw [← hp.setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding]
  rfl

/-- **Worked example: possible in one order only.** No formula gives the
inner integral of `e^{-y²}` over `[x, 1]`. In the other order the inner
integral is `y e^{-y²}`, and the value is `(1 - 1/e)/2 = 0.31606…`. -/
theorem one_order_only :
    (∫ x in (0 : ℝ)..1, ∫ y in x..1, exp (-y ^ 2)) =
      ∫ y in (0 : ℝ)..1, ∫ _x in (0 : ℝ)..y, exp (-y ^ 2) ∧
    (∀ y : ℝ, ∫ _x in (0 : ℝ)..y, exp (-y ^ 2) = y * exp (-y ^ 2)) ∧
    ∫ x in (0 : ℝ)..1, ∫ y in x..1, exp (-y ^ 2) = (1 - exp (-1)) / 2 ∧
    0.31606 < (1 - exp (-1)) / 2 ∧ (1 - exp (-1)) / 2 < 0.31607 := by
  have h1 := fubini_region (f := fun p => exp (-p.2 ^ 2)) (g := fun x => x)
    (h := fun _ => 1) (a := 0) (b := 1) zero_le_one (by fun_prop)
    (by fun_prop) (fun x hx => hx.2)
    (Continuous.continuousOn (by fun_prop))
  have h2 := fubini_region_swap (f := fun p => exp (-p.2 ^ 2))
    (g := fun _ => 0) (h := fun y => y) (c := 0) (d := 1) zero_le_one
    (by fun_prop) (by fun_prop) (fun x hx => hx.1)
    (Continuous.continuousOn (by fun_prop))
  have h3 : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc p.1 1} =
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ Icc 0 p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1.trans h3, h4⟩, h1, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h3, h4.trans h2⟩, h4, h2⟩
  have h4 : ∀ y : ℝ, ∫ _x in (0 : ℝ)..y, exp (-y ^ 2) = y * exp (-y ^ 2) := by
    intro y
    simp
  have h5 : (∫ x in (0 : ℝ)..1, ∫ y in x..1, exp (-y ^ 2)) =
      ∫ y in (0 : ℝ)..1, ∫ _x in (0 : ℝ)..y, exp (-y ^ 2) := by
    rw [← h1, ← h2, h3]
  have h6 : ∫ y in (0 : ℝ)..1, y * exp (-y ^ 2) = (1 - exp (-1)) / 2 := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y => -exp (-y ^ 2) / 2) (y * exp (-y ^ 2)) y := by
      intro y _
      have := (((hasDerivAt_pow 2 y).neg).exp.neg).div_const 2
      convert this using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
    ring
  have h7 := Real.exp_one_gt_d9
  have h8 := Real.exp_one_lt_d9
  have h9 : exp (-1) = (exp 1)⁻¹ := Real.exp_neg 1
  refine ⟨h5, h4, ?_, ?_, ?_⟩
  · rw [h5]
    simp only [h4, h6]
  · have : (exp 1)⁻¹ < 0.36788 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      exact lt_trans (by norm_num) h7
    rw [h9]
    linarith
  · have : 0.36787 < (exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      exact h8.trans (by norm_num)
    rw [h9]
    linarith

/-- For `x ≠ 0` the function `y/(x² + y²)` of `y` has the derivative
`(x² - y²)/(x² + y²)²`. -/
private lemma saddle_deriv {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun y => y / (x ^ 2 + y ^ 2))
      ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  have h : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h1 := (hasDerivAt_id y).div ((hasDerivAt_pow 2 y).const_add (x ^ 2)) h
  refine h1.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma saddle_inner {x : ℝ} (hx : x ≠ 0) (c : ℝ) :
    ∫ y in (0 : ℝ)..c, (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 =
      c / (x ^ 2 + c ^ 2) := by
  have hc : Continuous fun y : ℝ =>
      (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
    fun_prop (disch := intro y; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => saddle_deriv hx y) (hc.intervalIntegrable _ _)]
  simp

/-- **The two orders may differ.** For `f(x, y) = (x² - y²)/(x² + y²)²` on the
unit square the integral first over `y` and then over `x` is `π/4`; first over
`x` and then over `y` it is `-π/4`. -/
theorem two_orders_differ :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = π / 4 ∧
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = -(π / 4) := by
  have h1 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = π / 4 := by
    have h : ∀ x ∈ uIoc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1,
        (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = 1 / (1 + x ^ 2) := by
      intro x hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [saddle_inner hx.1.ne', one_pow, add_comm]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ h),
      integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero]
  refine ⟨h1, ?_⟩
  have h2 : ∀ x y : ℝ, (y ^ 2 - x ^ 2) / (y ^ 2 + x ^ 2) ^ 2 =
      -((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) := fun x y => by
    rw [← neg_div, neg_sub, add_comm]
  rw [← h1, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ => h2 y x

/-- **The hypothesis that fails.** For `x > 0` the integral of `|f|` over the
segment `0 ≤ y ≤ x` is `1/(2x)`, which has no finite integral at `0`; so `f`
is not integrable over the square, and Fubini's theorem says nothing. -/
theorem two_orders_reason :
    (∀ x : ℝ, 0 < x → ∫ y in (0 : ℝ)..x,
      |(x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2| = 1 / (2 * x)) ∧
    ¬ IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  constructor
  · intro x hx
    have h : ∀ y ∈ uIcc (0 : ℝ) x,
        |(x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2| =
          (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
      intro y hy
      rw [uIcc_of_le hx.le] at hy
      refine abs_of_nonneg (div_nonneg ?_ (by positivity))
      nlinarith [hy.1, hy.2]
    rw [intervalIntegral.integral_congr h, saddle_inner hx.ne']
    field_simp
    ring
  · intro h
    have h1 := fubini zero_le_one zero_le_one h
    have h2 := two_orders_differ
    have h3 := pi_pos
    have h4 := h1.1.symm.trans h1.2.1
    simp only at h4
    rw [h2.1, h2.2] at h4
    linarith

/-! ## 2. Change of variables -/

/-- The linear map of the plane with the matrix `(a b; c d)`. -/
noncomputable def planeMap (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma planeMap_det (a b c d : ℝ) :
    (planeMap a b c d).det = a * d - b * c := by
  rw [planeMap, ← Matrix.toLin_finTwoProd_toContinuousLinearMap,
    LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

/-- **The change of variables.** Let `Φ` be one-to-one on the measurable set
`U` of `ℝⁿ` and differentiable at its points, and let `J u` be the matrix of
its partial derivatives at `u`. Then `Φ(U)` has the volume `∫ |det J|`; a
function `f` is integrable over `Φ(U)` exactly when `|det J| f(Φ)` is
integrable over `U`; and the two integrals are equal. -/
theorem change_of_variables {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) {Φ : (Fin n → ℝ) → Fin n → ℝ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hΦ : ∀ u ∈ U, HasFDerivWithinAt Φ
      (LinearMap.toContinuousLinearMap (J u).mulVecLin) U u)
    (hi : InjOn Φ U) (f : (Fin n → ℝ) → ℝ) :
    volume (Φ '' U) = ∫⁻ u in U, ENNReal.ofReal |(J u).det| ∧
    (IntegrableOn f (Φ '' U) ↔
      IntegrableOn (fun u => |(J u).det| * f (Φ u)) U) ∧
    ∫ x in Φ '' U, f x = ∫ u in U, |(J u).det| * f (Φ u) := by
  have hdet : ∀ u, (LinearMap.toContinuousLinearMap (J u).mulVecLin).det =
      (J u).det := fun u => by
    rw [LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin]
  refine ⟨?_, ?_, ?_⟩
  · rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hU hΦ hi]
    simp only [hdet]
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU hΦ
      hi]
    simp only [hdet, smul_eq_mul]
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU hΦ hi]
    simp only [hdet, smul_eq_mul]

/-- **In dimension one** this is the rule of substitution. The absolute value
of `φ'` replaces the exchange of the two ends for a decreasing `φ`. -/
theorem change_one_dim {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, HasDerivWithinAt φ (φ' u) (Icc a b) u)
    (hi : InjOn φ (Icc a b)) (f : ℝ → ℝ) :
    ∫ x in φ '' Icc a b, f x = ∫ u in a..b, |φ' u| * f (φ u) := by
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc h hi,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  simp only [smul_eq_mul]

private lemma planeMap_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    planeMap a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp [planeMap]

/-- An integral over the image of a set of the plane under a linear map. -/
private lemma planeMap_integral {a b c d : ℝ} (h : a * d - b * c ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) (f : ℝ × ℝ → ℝ) :
    ∫ p in planeMap a b c d '' U, f p =
      |a * d - b * c| * ∫ q in U, f (planeMap a b c d q) := by
  have hi : InjOn (planeMap a b c d) U := by
    rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ e
    rw [planeMap_apply, planeMap_apply] at e
    simp only [Prod.mk.injEq] at e ⊢
    constructor
    · refine mul_left_cancel₀ h ?_
      linear_combination d * e.1 - b * e.2
    · refine mul_left_cancel₀ h ?_
      linear_combination a * e.2 - c * e.1
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun q _ => (planeMap a b c d).hasFDerivAt.hasFDerivWithinAt) hi]
  simp only [planeMap_det, smul_eq_mul]
  rw [integral_const_mul]

private lemma square_eq : (volume : Measure (ℝ × ℝ)).restrict
    (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
    (volume.restrict (Icc (-1 : ℝ) 1)).prod
      (volume.restrict (Icc (-1 : ℝ) 1)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- **Worked example.** On the square `|x| + |y| ≤ 1` the new variables
`u = x + y`, `v = x - y` run over `[-1, 1] × [-1, 1]`, and `dx dy = du dv/2`.
The integral of `e^{x + y}` is `e - 1/e`; the area is `2`. -/
theorem diamond_example :
    planeMap (1 / 2) (1 / 2) (1 / 2) (-1 / 2) ''
      (Icc (-1) 1 ×ˢ Icc (-1) 1) = {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1} ∧
    ∫ p in {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1}, exp (p.1 + p.2) =
      1 / 2 * ∫ q in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, exp q.1 ∧
    ∫ p in {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1}, exp (p.1 + p.2) =
      exp 1 - exp (-1) ∧
    volume.real {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1} = 2 := by
  have him : planeMap (1 / 2) (1 / 2) (1 / 2) (-1 / 2) ''
      (Icc (-1) 1 ×ˢ Icc (-1) 1) = {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1} := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_ofPred_eq, Prod.exists, mem_prod, mem_Icc]
    constructor
    · rintro ⟨u, v, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      rw [planeMap_apply] at h5
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      rcases abs_cases (1 / 2 * u + 1 / 2 * v) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (1 / 2 * u + -1 / 2 * v) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1, e2] <;> linarith
    · intro h
      have h1 := abs_le.1 ((abs_add_le x y).trans h)
      have h2 := abs_le.1 ((abs_sub x y).trans h)
      refine ⟨x + y, x - y, ⟨h1, h2⟩, ?_⟩
      rw [planeMap_apply]
      simp only [Prod.mk.injEq]
      constructor <;> ring
  have hm : MeasurableSet (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h1 : ∀ f : ℝ × ℝ → ℝ, ∫ p in {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1}, f p =
      1 / 2 * ∫ q in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        f (planeMap (1 / 2) (1 / 2) (1 / 2) (-1 / 2) q) := by
    intro f
    rw [← him, planeMap_integral (by norm_num) hm]
    norm_num
  have h2 : ∫ p in {p : ℝ × ℝ | |p.1| + |p.2| ≤ 1}, exp (p.1 + p.2) =
      1 / 2 * ∫ q in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, exp q.1 := by
    rw [h1]
    congr 1
    refine setIntegral_congr_fun hm fun q _ => ?_
    simp only [planeMap_apply]
    congr 1
    ring
  refine ⟨him, h2, ?_, ?_⟩
  · have h3 : (fun q : ℝ × ℝ => exp q.1) = fun q => exp q.1 * 1 :=
      funext fun q => (mul_one _).symm
    rw [h2, h3, square_eq,
      integral_prod_mul (fun u => exp u) (fun _ : ℝ => (1 : ℝ)),
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), integral_exp]
    simp only [smul_eq_mul]
    ring
  · have h3 := h1 fun _ => 1
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h3
    rw [h3, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num

/-! ### The speed of volume under a flow -/

section Flow

variable {n : ℕ}

/-- The divergence of the field `v` at `x`: the sum of the partial derivatives
`∂vᵢ/∂xᵢ`. -/
noncomputable def dvg (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, deriv (fun t => v (Function.update x i t) i) (x i)

/-- `Φ` is the flow of the field `v`: the point `x` starts at `Φ 0 x = x`, and
at every time `t` it moves with the velocity `v` of the place `Φ t x` where it
is. -/
structure IsFlow (v : (Fin n → ℝ) → Fin n → ℝ)
    (Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ) : Prop where
  start : ∀ x, Φ 0 x = x
  moves : ∀ x t, HasDerivAt (fun s => Φ s x) (v (Φ t x)) t

variable {v : (Fin n → ℝ) → Fin n → ℝ} {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ}
  {K : ℝ≥0}

/-- The theorem of Picard and Lindelöf gives every point the same time. -/
private lemma flow_short (hv : LipschitzWith K v) (x : Fin n → ℝ) :
    ∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧
      ∀ t ∈ Ioo (-(1 / (2 * (K + 1)) : ℝ)) (1 / (2 * (K + 1))),
        HasDerivAt γ (v (γ t)) t := by
  have hK : (0 : ℝ) ≤ K := K.2
  set T : ℝ := 1 / (2 * (K + 1)) with hT
  have hT0 : 0 < T := by positivity
  have hP : IsPicardLindelof (fun _ => v)
      (⟨0, neg_nonpos.2 hT0.le, hT0.le⟩ : Icc (-T) T) x ‖v x‖₊ 0
      (‖v x‖₊ + K * ‖v x‖₊) K := by
    refine ⟨fun _ _ => hv.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ y hy => ?_, ?_⟩
    · have h1 := hv.norm_sub_le y x
      have h2 : ‖v y‖ ≤ ‖v y - v x‖ + ‖v x‖ := by
        simpa using norm_add_le (v y - v x) (v x)
      have h3 : ‖y - x‖ ≤ ‖v x‖ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.1 hy
      have h4 := mul_le_mul_of_nonneg_left h3 hK
      push_cast
      linarith
    · push_cast
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      have h1 : T * (2 * (K + 1)) = 1 := by
        rw [hT]; field_simp
      nlinarith [norm_nonneg (v x), mul_nonneg hK hT0.le,
        mul_nonneg (norm_nonneg (v x)) (mul_nonneg hK hT0.le),
        mul_nonneg (norm_nonneg (v x)) hT0.le]
  obtain ⟨γ, h0, h1⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, fun t ht => (h1 t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-- **The flow exists.** A continuously differentiable field on `ℝⁿ` that
satisfies Lipschitz's condition has exactly one flow, and it is defined for
all times. The theorem of Picard and Lindelöf gives every point a solution for
the same short time, and the pieces are joined. -/
theorem flow_exists (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v) :
    ∃! Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ, IsFlow v Φ := by
  have hK : (0 : ℝ) ≤ K := K.2
  have hT0 : (0 : ℝ) < 1 / (2 * (K + 1)) := by positivity
  have key : ∀ x : Fin n → ℝ, ∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧
      ∀ t, HasDerivAt γ (v (γ t)) t := by
    intro x
    obtain ⟨γ, h0, h1⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn
      (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ) (v := v)
      (contMDiff_vectorSpace_iff_contDiff.2 hc) hT0 (fun y => by
        obtain ⟨γ, h0, h1⟩ := flow_short hv y
        exact ⟨γ, h0, fun t ht =>
          ((h1 t ht).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt⟩) x
    refine ⟨γ, h0, fun t => ?_⟩
    have h2 : HasFDerivAt γ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)) : ℝ →L[ℝ] Fin n → ℝ) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (h1 t)
    simpa using h2.hasDerivAt
  choose γ h0 h1 using key
  refine ⟨fun t x => γ x t, ⟨h0, h1⟩, fun Ψ hΨ => ?_⟩
  funext t x
  have := ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => univ)
    (K := K) (t₀ := 0) (f := fun s => Ψ s x) (g := γ x)
    (fun _ => hv.lipschitzOnWith) (fun u => ⟨hΨ.moves x u, mem_univ _⟩)
    (fun u => ⟨h1 x u, mem_univ _⟩) (by rw [hΨ.start, h0])
  exact congrFun this t

/-- After the time `t` the flow for the time `s` goes on: `Φ (s + t)` is
`Φ s` after `Φ t`. -/
theorem flow_add (hv : LipschitzWith K v) (h : IsFlow v Φ) (s t : ℝ)
    (x : Fin n → ℝ) : Φ (s + t) x = Φ s (Φ t x) := by
  have h1 : ∀ u, HasDerivAt (fun s => Φ (s + t) x) (v (Φ (u + t) x)) u :=
    fun u => (h.moves x (u + t)).comp_add_const u t
  have := ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => univ)
    (K := K) (t₀ := 0) (f := fun s => Φ (s + t) x) (g := fun s => Φ s (Φ t x))
    (fun _ => hv.lipschitzOnWith) (fun u => ⟨h1 u, mem_univ _⟩)
    (fun u => ⟨h.moves _ u, mem_univ _⟩) (by simp [h.start])
  exact congrFun this s

private lemma flow_rev (h : IsFlow v Φ) :
    IsFlow (fun x => -v x) (fun t => Φ (-t)) :=
  ⟨fun x => by simp [h.start], fun x t => by
    have := (h.moves x (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using this⟩

private lemma flow_back (hv : LipschitzWith K v) (h : IsFlow v Φ) (t : ℝ)
    (x : Fin n → ℝ) : Φ (-t) (Φ t x) = x := by
  rw [← flow_add hv h, neg_add_cancel, h.start]

private lemma flow_cont (h : IsFlow v Φ) (x : Fin n → ℝ) :
    Continuous fun s => Φ s x :=
  continuous_iff_continuousAt.2 fun t => (h.moves x t).continuousAt

private lemma flow_lip (hv : LipschitzWith K v) (h : IsFlow v Φ) {t : ℝ}
    (ht : 0 ≤ t) (x y : Fin n → ℝ) :
    dist (Φ t x) (Φ t y) ≤ dist x y * exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => v) (K := K)
    (f := fun s => Φ s x) (g := fun s => Φ s y) (a := 0) (b := t)
    (δ := dist x y) (fun _ => hv) (flow_cont h x).continuousOn
    (fun s _ => (h.moves x s).hasDerivWithinAt) (flow_cont h y).continuousOn
    (fun s _ => (h.moves y s).hasDerivWithinAt) (by simp [h.start]) t
    (right_mem_Icc.2 ht)
  simpa using this

private lemma neg_lip (hv : LipschitzWith K v) :
    LipschitzWith K fun x => -v x :=
  hv.neg

private lemma flow_lipschitz (hv : LipschitzWith K v) (h : IsFlow v Φ)
    (t : ℝ) : LipschitzWith (Real.toNNReal (exp (K * |t|))) (Φ t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (exp_pos _).le, mul_comm]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact flow_lip hv h ht x y
  · have := flow_lip (neg_lip hv) (flow_rev h) (neg_nonneg.2 ht) x y
    simpa [abs_of_nonpos ht] using this

/-- In a short time no point of a ball goes far. -/
private lemma flow_small (hv : LipschitzWith K v) (h : IsFlow v Φ) (r : ℝ)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ s ∈ Icc 0 δ, ∀ x : Fin n → ℝ, ‖x‖ ≤ r →
      ‖Φ s x - x‖ ≤ η := by
  set C := ‖v 0‖ + K * max r 0 with hC
  have hC0 : 0 ≤ C := by positivity
  have hvC : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → ‖v x‖ ≤ C := fun x hx => by
    have h1 := hv.norm_sub_le x 0
    rw [sub_zero] at h1
    have h2 : ‖v x‖ ≤ ‖v x - v 0‖ + ‖v 0‖ := by
      simpa using norm_add_le (v x - v 0) (v 0)
    have h3 : (K : ℝ) * ‖x‖ ≤ K * max r 0 :=
      mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) K.2
    linarith
  have hcont : Tendsto (gronwallBound 0 K C) (𝓝 0) (𝓝 0) := by
    have h1 := (hasDerivAt_gronwallBound 0 K C 0).continuousAt.tendsto
    rwa [gronwallBound_x0] at h1
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1
    (hcont.eventually (gt_mem_nhds hη))
  refine ⟨δ / 2, half_pos hδ, fun s hs x hx => ?_⟩
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s => Φ s x - x) (f' := fun s => v (Φ s x)) (δ := 0) (K := K)
    (ε := C) (a := 0) (b := s)
    ((flow_cont h x).sub continuous_const).continuousOn
    (fun u _ => ((h.moves x u).sub_const x).hasDerivWithinAt)
    (by simp [h.start]) (fun u _ => by
      have h1 := hv.norm_sub_le (Φ u x) x
      have h2 : ‖v (Φ u x)‖ ≤ ‖v (Φ u x) - v x‖ + ‖v x‖ := by
        simpa using norm_add_le (v (Φ u x) - v x) (v x)
      linarith [hvC x hx]) s (right_mem_Icc.2 hs.1)
  rw [sub_zero] at h1
  have h2 := H (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2])
  exact h1.trans h2.le

/-- **The main estimate.** On a ball the flow after a short time `t` differs
from the straight step `x ↦ x + t v(x)` by a map that changes distances by at
most `ε t` times the distance. -/
private lemma flow_close (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc 0 δ, ∀ x y : Fin n → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(Φ t x - Φ t y) - ((x + t • v x) - (y + t • v y))‖ ≤
        ε * ‖x - y‖ * t := by
  have hD : Continuous (fderiv ℝ v) := hc.continuous_fderiv one_ne_zero
  have hK : (0 : ℝ) ≤ K := K.2
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Fin n → ℝ) (r + 1)
      ).uniformContinuousOn_of_continuous hD.continuousOn) (ε / 4)
    (by positivity)
  obtain ⟨δ₂, hδ₂, H₂⟩ := flow_small hv h r (η := min (δ₁ / 2) 1)
    (by positivity)
  have hlog : 0 < log 2 := log_pos one_lt_two
  refine ⟨min δ₂ (min (log 2 / (K + 1)) (ε / (4 * (K ^ 2 + 1)))),
    by positivity, fun t ht x y hx hy => ?_⟩
  -- facts for every time `s` up to `t`
  have hs : ∀ s ∈ Icc 0 t, s ∈ Icc 0 δ₂ ∧ exp (K * s) ≤ 2 ∧
      K * (2 * K * s) ≤ ε / 2 := by
    intro s hs
    have h1 : s ≤ min δ₂ (min (log 2 / (K + 1)) (ε / (4 * (K ^ 2 + 1)))) :=
      hs.2.trans ht.2
    have h2 := h1.trans (min_le_left _ _)
    have h3 := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨⟨hs.1, h2⟩, ?_, ?_⟩
    · rw [← Real.exp_log two_pos]
      refine exp_le_exp.2 ?_
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith [hs.1]
    · rw [le_div_iff₀ (by positivity)] at h4
      nlinarith [hs.1, sq_nonneg (K : ℝ)]
  have h2 : ∀ s ∈ Icc 0 t, ‖Φ s x - Φ s y‖ ≤ 2 * ‖x - y‖ := by
    intro s hs'
    have h1 := flow_lip hv h hs'.1 x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hs s hs').2.1 (norm_nonneg _)
  have h3 : ∀ s ∈ Icc 0 t, ‖(Φ s x - Φ s y) - (x - y)‖ ≤
      2 * K * ‖x - y‖ * s := by
    intro s hs'
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => Φ s x - Φ s y) (f' := fun s => v (Φ s x) - v (Φ s y))
      (a := 0) (b := s) (C := 2 * K * ‖x - y‖)
      (fun u _ => ((h.moves x u).sub (h.moves y u)).hasDerivWithinAt)
      (fun u hu => by
        have h4 := hv.norm_sub_le (Φ u x) (Φ u y)
        have h5 := h2 u ⟨hu.1, hu.2.le.trans hs'.2⟩
        calc ‖v (Φ u x) - v (Φ u y)‖ ≤ K * ‖Φ u x - Φ u y‖ := h4
          _ ≤ K * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left h5 hK
          _ = 2 * K * ‖x - y‖ := by ring) s (right_mem_Icc.2 hs'.1)
    simpa [h.start] using h1
  -- the difference of the velocities
  have h4 : ∀ s ∈ Icc 0 t, ‖(v (Φ s x) - v (Φ s y)) - (v x - v y)‖ ≤
      ε * ‖x - y‖ := by
    intro s hs'
    set a := Φ s x with ha
    set b := Φ s y with hb
    have hax : ‖a - x‖ ≤ min (δ₁ / 2) 1 := H₂ s (hs s hs').1 x hx
    have hby : ‖b - y‖ ≤ min (δ₁ / 2) 1 := H₂ s (hs s hs').1 y hy
    have h5 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun τ : ℝ => v (b + τ • (a - b)) - v (y + τ • (x - y)))
      (f' := fun τ : ℝ => fderiv ℝ v (b + τ • (a - b)) (a - b) -
        fderiv ℝ v (y + τ • (x - y)) (x - y)) (C := ε * ‖x - y‖)
      (fun τ _ => by
        have hl : ∀ p w : Fin n → ℝ,
            HasDerivAt (fun τ : ℝ => p + τ • w) w τ :=
          fun p w => by
            simpa using ((hasDerivAt_id τ).smul_const w).const_add p
        have hd : ∀ p, HasFDerivAt v (fderiv ℝ v p) p := fun p =>
          (hc.differentiable one_ne_zero p).hasFDerivAt
        exact (((hd _).comp_hasDerivAt τ (hl b (a - b))).sub
          ((hd _).comp_hasDerivAt τ (hl y (x - y)))).hasDerivWithinAt)
      (fun τ hτ => ?_)
    · simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h5
      have e : v a - v b - (v x - v y) = v a - v x - (v b - v y) := by abel
      rw [e]
      exact h5
    · set p' := b + τ • (a - b) with hp'
      set p := y + τ • (x - y) with hp
      have h6 : ‖p' - p‖ ≤ min (δ₁ / 2) 1 := by
        have e : p' - p = (1 - τ) • (b - y) + τ • (a - x) := by
          rw [hp', hp]
          module
        have h7 : 0 ≤ 1 - τ := by linarith [hτ.2]
        calc ‖p' - p‖ ≤ ‖(1 - τ) • (b - y)‖ + ‖τ • (a - x)‖ := by
              rw [e]; exact norm_add_le _ _
          _ = (1 - τ) * ‖b - y‖ + τ * ‖a - x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h7,
                Real.norm_of_nonneg hτ.1]
          _ ≤ (1 - τ) * min (δ₁ / 2) 1 + τ * min (δ₁ / 2) 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hby h7)
                (mul_le_mul_of_nonneg_left hax hτ.1)
          _ = min (δ₁ / 2) 1 := by ring
      have hpr : ‖p‖ ≤ r := by
        have e : p = (1 - τ) • y + τ • x := by
          rw [hp]
          module
        have h7 : 0 ≤ 1 - τ := by linarith [hτ.2]
        calc ‖p‖ ≤ ‖(1 - τ) • y‖ + ‖τ • x‖ := by
              rw [e]; exact norm_add_le _ _
          _ = (1 - τ) * ‖y‖ + τ * ‖x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h7,
                Real.norm_of_nonneg hτ.1]
          _ ≤ (1 - τ) * r + τ * r :=
              add_le_add (mul_le_mul_of_nonneg_left hy h7)
                (mul_le_mul_of_nonneg_left hx hτ.1)
          _ = r := by ring
      have hp'r : ‖p'‖ ≤ r + 1 := by
        have h7 : ‖p'‖ ≤ ‖p' - p‖ + ‖p‖ := by
          simpa using norm_add_le (p' - p) p
        linarith [h6.trans (min_le_right _ _)]
      have h8 := H₁ p' (by simpa using hp'r) p (by
        simpa using hpr.trans (by linarith : r ≤ r + 1)) (by
          rw [dist_eq_norm]
          linarith [h6.trans (min_le_left _ _)])
      rw [dist_eq_norm] at h8
      have h9 : ‖fderiv ℝ v p‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hv
      have e : fderiv ℝ v p' (a - b) - fderiv ℝ v p (x - y) =
          (fderiv ℝ v p' - fderiv ℝ v p) (a - b) +
            fderiv ℝ v p ((a - b) - (x - y)) := by
        have e1 : (fderiv ℝ v p' - fderiv ℝ v p) (a - b) =
            fderiv ℝ v p' (a - b) - fderiv ℝ v p (a - b) := rfl
        rw [map_sub (fderiv ℝ v p) (a - b) (x - y), e1]
        abel
      have h10 := (fderiv ℝ v p' - fderiv ℝ v p).le_opNorm (a - b)
      have h11 := (fderiv ℝ v p).le_opNorm ((a - b) - (x - y))
      have h12 := h2 s hs'
      have h13 := h3 s hs'
      have h14 := (hs s hs').2.2
      have h15 := norm_nonneg (x - y)
      rw [e]
      calc _ ≤ ‖(fderiv ℝ v p' - fderiv ℝ v p) (a - b)‖ +
            ‖fderiv ℝ v p ((a - b) - (x - y))‖ := norm_add_le _ _
        _ ≤ ε / 4 * (2 * ‖x - y‖) + K * (2 * K * ‖x - y‖ * s) :=
            add_le_add (h10.trans (mul_le_mul h8.le h12 (norm_nonneg _)
              (by positivity))) (h11.trans (mul_le_mul h9 h13 (norm_nonneg _)
                hK))
        _ = (ε / 2 + K * (2 * K * s)) * ‖x - y‖ := by ring
        _ ≤ ε * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) h15
  have h5 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => (Φ s x - Φ s y) - ((x + s • v x) - (y + s • v y)))
    (f' := fun s => (v (Φ s x) - v (Φ s y)) - (v x - v y))
    (a := 0) (b := t) (C := ε * ‖x - y‖)
    (fun s _ => by
      have hl : ∀ p w : Fin n → ℝ, HasDerivAt (fun τ : ℝ => p + τ • w) w s :=
        fun p w => by
          simpa using ((hasDerivAt_id s).smul_const w).const_add p
      exact (((h.moves x s).sub (h.moves y s)).sub
        ((hl x (v x)).sub (hl y (v y)))).hasDerivWithinAt)
    (fun s hs' => h4 s ⟨hs'.1, hs'.2.le⟩) t (right_mem_Icc.2 ht.1)
  simpa [h.start] using h5

private lemma flow_close_two (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t| ≤ δ → ∀ x y : Fin n → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(Φ t x - Φ t y) - ((x + t • v x) - (y + t • v y))‖ ≤
        ε * ‖x - y‖ * |t| := by
  obtain ⟨δ₁, h₁, H₁⟩ := flow_close hc hv h r hε
  obtain ⟨δ₂, h₂, H₂⟩ := flow_close hc.neg (neg_lip hv) (flow_rev h) r hε
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun t ht x y hx hy => ?_⟩
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact H₁ t ⟨h0, ht.trans (min_le_left _ _)⟩ x y hx hy
  · rw [abs_of_nonpos h0] at ht ⊢
    have := H₂ (-t) ⟨neg_nonneg.2 h0, ht.trans (min_le_right _ _)⟩ x y hx hy
    simpa using this

/-- If `f` changes the distances of the points of `S` at most `C` times as
much as `g`, then the volume of `f(S)` is at most `Cⁿ` times that of
`g(S)`. -/
private lemma image_volume_le {f g : (Fin n → ℝ) → Fin n → ℝ}
    {S : Set (Fin n → ℝ)} {C : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    volume (f '' S) ≤ (C : ℝ≥0∞) ^ n * volume (g '' S) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : (Fin n → ℝ) → Fin n → ℝ,
      ∀ x ∈ S, T (g x) = f x := by
    refine ⟨fun z => if hz : ∃ x ∈ S, g x = z then f hz.choose else 0,
      fun x hx => ?_⟩
    have hz : ∃ y ∈ S, g y = g x := ⟨x, hx, rfl⟩
    simp only [dite_eq_left hz]
    have := h _ hz.choose_spec.1 x hx
    rw [hz.choose_spec.2, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  have h1 : LipschitzOnWith C T (g '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hT x hx, hT y hy]
    exact h x hx y hy
  have h2 := h1.hausdorffMeasure_image_le (d := n) (Nat.cast_nonneg n)
  have h3 : T '' (g '' S) = f '' S := by
    rw [image_image]
    exact image_congr hT
  have h4 : (Measure.hausdorffMeasure (n : ℝ) : Measure (Fin n → ℝ)) =
      volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin n)
  rw [h3, h4] at h2
  simpa using h2

private lemma pow_near {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) :
    (1 + u) ^ n ≤ 1 + (2 ^ n - 1) * u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + u)
    rw [pow_succ, pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg h0 (sub_nonneg.2 h1))]

/-- The matrix of the partial derivatives of the field. -/
private noncomputable def jac (v : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  LinearMap.toMatrix' (fderiv ℝ v x : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)

private lemma jac_deriv (hc : ContDiff ℝ 1 v) (x : Fin n → ℝ) :
    HasFDerivAt v (LinearMap.toContinuousLinearMap
      (Matrix.of (jac v x)).mulVecLin) x := by
  have h1 := (hc.differentiable one_ne_zero x).hasFDerivAt
  refine h1.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  have h2 := LinearMap.toMatrix'_mulVec
    (fderiv ℝ v x : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) w
  exact h2.symm

private lemma jac_cont (hc : ContDiff ℝ 1 v) : Continuous (jac v) := by
  have hD : Continuous (fderiv ℝ v) := hc.continuous_fderiv one_ne_zero
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : ∀ x, jac v x i j = fderiv ℝ v x (Pi.single j 1) i := fun x => by
    simp [jac, LinearMap.toMatrix'_apply]
  simp only [h1]
  exact (continuous_apply i).comp (hD.clm_apply continuous_const)

private lemma jac_trace (hc : ContDiff ℝ 1 v) (x : Fin n → ℝ) :
    (Matrix.of (jac v x)).trace = dvg v x :=
  (IntroMatrices.near_identity_jacobian (jac_deriv hc x)).2.1

private lemma dvg_cont (hc : ContDiff ℝ 1 v) : Continuous (dvg v) := by
  have h1 : dvg v = fun x => ∑ i, jac v x i i := by
    funext x
    rw [← jac_trace hc x]
    rfl
  rw [h1]
  have h2 := jac_cont hc
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp h2)

/-- The determinant of `I + tM` as a function of `t` and of the entries. -/
private lemma det_smooth : ContDiff ℝ 1 fun p : ℝ × (Fin n → Fin n → ℝ) =>
    (1 + p.1 • Matrix.of p.2 : Matrix (Fin n) (Fin n) ℝ).det := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ ?_
  refine contDiff_prod fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  have h1 : ContDiff ℝ 1 fun p : ℝ × (Fin n → Fin n → ℝ) => p.2 (σ i) i :=
    (contDiff_apply_apply ℝ (σ i) i).comp contDiff_snd
  exact contDiff_const.add (contDiff_fst.mul h1)

/-- The volume after the straight step `x ↦ x + t v(x)`. -/
private lemma step_volume (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {t : ℝ} (ht : |t| * K < 1) :
    volume.real ((fun x => x + t • v x) '' S) =
      ∫ x in S, |(1 + t • Matrix.of (jac v x)).det| := by
  have hi : InjOn (fun x => x + t • v x) S := by
    intro x _ y _ hxy
    have h1 : x - y = -(t • (v x - v y)) := by
      have h2 : x + t • v x = y + t • v y := hxy
      rw [smul_sub]
      linear_combination (exp := 1) h2
    have h3 : ‖x - y‖ ≤ |t| * K * ‖x - y‖ := by
      calc ‖x - y‖ = |t| * ‖v x - v y‖ := by
            conv_lhs => rw [h1]
            rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (K * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (hv.norm_sub_le x y) (abs_nonneg t)
        _ = _ := by ring
    have h4 : ‖x - y‖ = 0 := by
      by_contra h5
      have h6 : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h5)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => ((IntroMatrices.near_identity_jacobian
      (jac_deriv hc x)).1 t).hasFDerivWithinAt) hi fun _ => (1 : ℝ)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  refine setIntegral_congr_fun hS fun x _ => ?_
  simp only [smul_eq_mul, mul_one, LinearMap.det_toContinuousLinearMap,
    Matrix.det_mulVecLin]

/-- On a bounded set the determinants change at a bounded rate. -/
private lemma det_rate (hc : ContDiff ℝ 1 v) {S : Set (Fin n → ℝ)}
    (hb : Bornology.IsBounded S) : ∃ C : ℝ≥0, ∀ x ∈ S,
      LipschitzOnWith C (fun t : ℝ => |(1 + t • Matrix.of (jac v x)).det|)
        (Icc (-1) 1) := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ
      (jac v '' Metric.closedBall (0 : Fin n → ℝ) r)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).image (jac_cont hc))
  have h0 := (det_smooth (n := n)).locallyLipschitz.locallyLipschitzOn
    (s := Icc (-1 : ℝ) 1 ×ˢ (jac v '' Metric.closedBall (0 : Fin n → ℝ) r))
  obtain ⟨C, hC⟩ := h0.exists_lipschitzOnWith_of_compact hcomp
  refine ⟨C, fun x hx => LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  have hx' : jac v x ∈ jac v '' Metric.closedBall 0 r := ⟨x, hr hx, rfl⟩
  have h2 := hC.dist_le_mul (s, jac v x) ⟨hs, hx'⟩ (t, jac v x) ⟨ht, hx'⟩
  have h3 : dist (s, jac v x) (t, jac v x) = dist s t := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [h3] at h2
  refine le_trans ?_ h2
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_abs_sub_abs_le _ _

/-- The derivative of that volume at `t = 0` is the integral of the
divergence: the trace is the derivative of the determinant. -/
private lemma step_deriv (hc : ContDiff ℝ 1 v) {S : Set (Fin n → ℝ)}
    (hb : Bornology.IsBounded S) (hS : MeasurableSet S) :
    HasDerivAt (fun t : ℝ => ∫ x in S, |(1 + t • Matrix.of (jac v x)).det|)
      (∫ x in S, dvg v x) 0 := by
  obtain ⟨C, hC⟩ := det_rate hc hb
  have hfin : volume S ≠ ⊤ := hb.measure_lt_top.ne
  have hdet : ∀ t : ℝ, Continuous fun x =>
      |(1 + t • Matrix.of (jac v x)).det| := fun t =>
    (det_smooth.continuous.comp (continuous_const.prodMk (jac_cont hc))).abs
  have h1 : IntegrableOn
      (fun x => |(1 + (0 : ℝ) • Matrix.of (jac v x)).det|) S := by
    simp only [zero_smul, add_zero, Matrix.det_one, abs_one]
    exact integrableOn_const hfin
  have h2 : ∀ᵐ x ∂(volume.restrict S), LipschitzOnWith (Real.nnabs (C : ℝ))
      (fun t : ℝ => |(1 + t • Matrix.of (jac v x)).det|) (Icc (-1) 1) := by
    refine (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_)
    have h1 : Real.nnabs (C : ℝ) = C := by simp
    rw [h1]
    exact hC x hx
  have h3 : ∀ x, HasDerivAt
      (fun t : ℝ => |(1 + t • Matrix.of (jac v x)).det|) (dvg v x) 0 := by
    intro x
    have h1 := IntroMatrices.trace_is_derivative (Matrix.of (jac v x))
    rw [jac_trace hc] at h1
    have h2 : HasDerivAt (|·|) 1
        ((1 + (0 : ℝ) • Matrix.of (jac v x)).det) := by
      simp only [zero_smul, add_zero, Matrix.det_one]
      exact hasDerivAt_abs_pos one_pos
    have h3 := h2.comp (0 : ℝ) h1
    rwa [one_mul] at h3
  have h4 : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable
      (fun x => |(1 + t • Matrix.of (jac v x)).det|) (volume.restrict S) :=
    Eventually.of_forall fun t => (hdet t).aestronglyMeasurable
  have h6 : AEStronglyMeasurable (dvg v) (volume.restrict S) :=
    (dvg_cont hc).aestronglyMeasurable
  have h7 : Integrable (fun _ : Fin n → ℝ => (C : ℝ)) (volume.restrict S) :=
    integrableOn_const hfin
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict S) (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1)
    (F := fun (t : ℝ) x => |(1 + t • Matrix.of (jac v x)).det|)
    (F' := dvg v) (bound := fun _ => (C : ℝ)) h4 h5 h1 h6 h2 h7
    (ae_of_all _ h3)
  exact key.2

/-- In a short time the flow and the straight step change the distances of two
points of a ball in almost the same ratio. -/
private lemma flow_step (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → |t| * K < 1 ∧ ε * |t| ≤ 1 ∧
      ∀ x y : Fin n → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      dist (Φ t x) (Φ t y) ≤
        (1 + ε * |t|) * dist (x + t • v x) (y + t • v y) ∧
      dist (x + t • v x) (y + t • v y) ≤
        (1 + ε * |t|) * dist (Φ t x) (Φ t y) ∧
      dist (Φ t x) (Φ t y) ≤ 2 * dist x y ∧
      dist (x + t • v x) (y + t • v y) ≤ 2 * dist x y := by
  obtain ⟨δ₁, h₁, H₁⟩ := flow_close_two hc hv h r (half_pos hε)
  have hK : (0 : ℝ) ≤ K := K.2
  have hlog : 0 < log 2 := log_pos one_lt_two
  refine ⟨min δ₁ (min (log 2 / (K + 1)) (min (1 / (2 * (K + 1))) (1 / ε))),
    by positivity, fun t ht => ?_⟩
  have ht0 := abs_nonneg t
  have e1 : |t| ≤ δ₁ := ht.trans (min_le_left _ _)
  have e2 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have e4 := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at e2 e3 e4
  have e5 : |t| * K ≤ 1 / 2 := by nlinarith
  have e6 : exp (K * |t|) ≤ 2 := by
    rw [← Real.exp_log two_pos]
    exact exp_le_exp.2 (by nlinarith)
  refine ⟨by linarith, by linarith, fun x y hx hy => ?_⟩
  have h1 := H₁ t e1 x y hx hy
  -- the straight step and the flow at most double, and at most halve
  have h2 : ‖t • v x - t • v y‖ ≤ 1 / 2 * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v x - v y‖ ≤ |t| * (K * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hv.norm_sub_le x y) ht0
      _ = |t| * K * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e5 (norm_nonneg _)
  have e : x + t • v x - (y + t • v y) = (x - y) + (t • v x - t • v y) := by
    abel
  have h3 : ‖x - y‖ ≤ 2 * ‖x + t • v x - (y + t • v y)‖ := by
    have h4 : ‖x - y‖ ≤ ‖x + t • v x - (y + t • v y)‖ +
        ‖t • v x - t • v y‖ := by
      have h5 := norm_sub_le (x + t • v x - (y + t • v y))
        (t • v x - t • v y)
      rw [e, add_sub_cancel_right] at h5
      rw [e]
      exact h5
    linarith
  have h4 : ‖x + t • v x - (y + t • v y)‖ ≤ 2 * ‖x - y‖ := by
    rw [e]
    have h5 := norm_add_le (x - y) (t • v x - t • v y)
    linarith [norm_nonneg (x - y)]
  have h5 : ∀ (s : ℝ) (a b : Fin n → ℝ), |s| = |t| →
      ‖Φ s a - Φ s b‖ ≤ 2 * ‖a - b‖ := by
    intro s a b hs
    have h6 := (flow_lipschitz hv h s).dist_le_mul a b
    rw [Real.coe_toNNReal _ (exp_pos _).le, hs, dist_eq_norm,
      dist_eq_norm] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right e6 (norm_nonneg _))
  have h6 : ‖x - y‖ ≤ 2 * ‖Φ t x - Φ t y‖ := by
    have h7 := h5 (-t) (Φ t x) (Φ t y) (abs_neg t)
    rwa [flow_back hv h, flow_back hv h] at h7
  have h7 : ε / 2 * ‖x - y‖ * |t| = ε * |t| / 2 * ‖x - y‖ := by ring
  rw [h7] at h1
  have h8 : 0 ≤ ε * |t| := by positivity
  simp only [dist_eq_norm]
  refine ⟨?_, ?_, h5 t x y rfl, h4⟩
  · have h9 := norm_add_le (Φ t x - Φ t y - (x + t • v x - (y + t • v y)))
      (x + t • v x - (y + t • v y))
    rw [sub_add_cancel] at h9
    nlinarith
  · have h9 := norm_sub_le (Φ t x - Φ t y)
      (Φ t x - Φ t y - (x + t • v x - (y + t • v y)))
    rw [sub_sub_cancel] at h9
    nlinarith

/-- From distances to volumes, with real numbers. -/
private lemma volume_compare {f g : (Fin n → ℝ) → Fin n → ℝ}
    {S : Set (Fin n → ℝ)} {C : ℝ} (hC : 0 ≤ C) (hg : volume (g '' S) ≠ ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ C * dist (g x) (g y)) :
    volume.real (f '' S) ≤ C ^ n * volume.real (g '' S) := by
  lift C to ℝ≥0 using hC
  have h1 := image_volume_le h
  have h2 : (C : ℝ≥0∞) ^ n * volume (g '' S) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hg
  have h3 := ENNReal.toReal_mono h2 h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at h3
  exact h3

/-- The theorem at the time `t = 0`. -/
private lemma flow_start (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S)
    (hS : MeasurableSet S) :
    HasDerivAt (fun t => volume.real (Φ t '' S)) (∫ x in S, dvg v x) 0 := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hr' : ∀ x ∈ S, ‖x‖ ≤ r := fun x hx => by simpa using hr hx
  set V := volume.real S with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hSfin : volume S ≠ ⊤ := hb.measure_lt_top.ne
  set Ψ : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t x => x + t • v x with hΨ
  -- the volumes of the flow and of the straight step differ by `o(t)`
  have key : ∀ c > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖volume.real (Φ t '' S) - volume.real (Ψ t '' S)‖ ≤ c * ‖t‖ := by
    intro c hc0
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    set ε := c / (2 ^ n * (2 ^ n * (V + 1))) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨δ, hδ, H⟩ := flow_step hc hv h r hε0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| ≤ δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ht.le
    obtain ⟨h1, h2, h3⟩ := H t ht'
    set u := ε * |t| with hu
    have hu0 : 0 ≤ u := by positivity
    have hid : volume.real ((fun x => x) '' S) = V := by rw [image_id']
    have hidf : volume ((fun x => x) '' S) ≠ ⊤ := by rwa [image_id']
    have f1 : volume.real (Φ t '' S) ≤ 2 ^ n * V := by
      rw [← hid]
      exact volume_compare zero_le_two hidf fun x hx y hy =>
        (h3 x y (hr' x hx) (hr' y hy)).2.2.1
    have f2 : volume.real (Ψ t '' S) ≤ 2 ^ n * V := by
      rw [← hid]
      exact volume_compare zero_le_two hidf fun x hx y hy =>
        (h3 x y (hr' x hx) (hr' y hy)).2.2.2
    have g0 : ∀ (T : (Fin n → ℝ) → Fin n → ℝ), (∀ x ∈ S, ∀ y ∈ S,
        dist (T x) (T y) ≤ 2 * dist x y) → volume (T '' S) ≠ ⊤ := by
      intro T hT
      obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hb
      have h5 : Bornology.IsBounded (T '' S) := by
        refine Metric.isBounded_iff.2 ⟨2 * D, ?_⟩
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact (hT x hx y hy).trans
          (mul_le_mul_of_nonneg_left (hD hx hy) zero_le_two)
      exact h5.measure_lt_top.ne
    have g1 := g0 (Φ t) fun x hx y hy =>
      (h3 x y (hr' x hx) (hr' y hy)).2.2.1
    have g2 := g0 (Ψ t) fun x hx y hy =>
      (h3 x y (hr' x hx) (hr' y hy)).2.2.2
    have k1 : volume.real (Φ t '' S) ≤ (1 + u) ^ n * volume.real (Ψ t '' S) :=
      volume_compare (by positivity) g2 fun x hx y hy =>
        (h3 x y (hr' x hx) (hr' y hy)).1
    have k2 : volume.real (Ψ t '' S) ≤ (1 + u) ^ n * volume.real (Φ t '' S) :=
      volume_compare (by positivity) g1 fun x hx y hy =>
        (h3 x y (hr' x hx) (hr' y hy)).2.1
    have k3 : (1 + u) ^ n - 1 ≤ 2 ^ n * u := by
      have := pow_near hu0 h2 n
      nlinarith
    have k4 : (0 : ℝ) ≤ volume.real (Φ t '' S) := measureReal_nonneg
    have k5 : (0 : ℝ) ≤ volume.real (Ψ t '' S) := measureReal_nonneg
    have k6 : 2 ^ n * u * (2 ^ n * V) ≤ c * |t| := by
      have e1 : 2 ^ n * u * (2 ^ n * V) = c * |t| * (V / (V + 1)) := by
        rw [hu, hε]
        field_simp
      rw [e1]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    have k7 : 0 ≤ 2 ^ n * u := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor
    · have k8 := mul_le_mul k3 f1 k4 k7
      nlinarith
    · have k8 := mul_le_mul k3 f2 k5 k7
      nlinarith
  -- the volume of the straight step has the derivative `∫ div v`
  have hstep : HasDerivAt (fun t => volume.real (Ψ t '' S))
      (∫ x in S, dvg v x) 0 := by
    refine (step_deriv hc hb hS).congr_of_eventuallyEq ?_
    have hK : (0 : ℝ) ≤ K := K.2
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (by positivity : (0 : ℝ) < 1 / (K + 1))] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      lt_div_iff₀ (by positivity)] at ht
    exact step_volume hc hv hS (by nlinarith [abs_nonneg t])
  have hdiff : HasDerivAt
      (fun t => volume.real (Φ t '' S) - volume.real (Ψ t '' S)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc0
    have e0 : volume.real (Φ 0 '' S) - volume.real (Ψ 0 '' S) = 0 := by
      have e1 : Φ 0 '' S = S := by
        have : Φ 0 = id := funext h.start
        rw [this, image_id]
      have e2 : Ψ 0 '' S = S := by simp [hΨ]
      rw [e1, e2, sub_self]
    simpa only [zero_add, e0, sub_zero, smul_zero] using key c hc0
  simpa only [sub_add_cancel, zero_add] using hdiff.fun_add hstep

/-- **The speed of volume under a flow.** Let `v` be a continuously
differentiable field on `ℝⁿ` that satisfies Lipschitz's condition, `Φ` its
flow, and `S` a bounded measurable set. Then at every time the volume of the
moved set `Φ t (S)` changes at the rate `∫ div v` over the moved set. -/
theorem flow_volume (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) {S : Set (Fin n → ℝ)} (hb : Bornology.IsBounded S)
    (hS : MeasurableSet S) (t : ℝ) :
    HasDerivAt (fun s => volume.real (Φ s '' S))
      (∫ x in Φ t '' S, dvg v x) t := by
  have hb' : Bornology.IsBounded (Φ t '' S) :=
    (flow_lipschitz hv h t).isBounded_image hb
  have hS' : MeasurableSet (Φ t '' S) := by
    have e : Φ t '' S = Φ (-t) ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [mem_preimage, flow_back hv h]
      · intro hy
        have := flow_back hv h (-t) y
        rw [neg_neg] at this
        exact ⟨Φ (-t) y, hy, this⟩
    rw [e]
    exact (flow_lipschitz hv h (-t)).continuous.measurable hS
  have h1 := flow_start hc hv h hb' hS'
  have h2 : (fun s => volume.real (Φ s '' S)) =
      fun s => volume.real (Φ (s - t) '' (Φ t '' S)) := by
    funext s
    rw [image_image]
    congr 2
    funext x
    rw [← flow_add hv h, sub_add_cancel]
  rw [h2]
  have h3 : HasDerivAt (fun s : ℝ => s - t) 1 t :=
    (hasDerivAt_id t).sub_const t
  have h1' : HasDerivAt (fun s => volume.real (Φ s '' (Φ t '' S)))
      (∫ x in Φ t '' S, dvg v x) (t - t) := by rwa [sub_self]
  have h4 := HasDerivAt.comp (h := fun s : ℝ => s - t) t h1' h3
  simpa only [Function.comp_def, mul_one] using h4

/-- **Constant divergence.** If `div v = c` everywhere, then the volume of the
moved set is `e^{ct}` times the volume of the set. -/
theorem flow_const_div (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) {c : ℝ} (hd : ∀ x, dvg v x = c) {S : Set (Fin n → ℝ)}
    (hb : Bornology.IsBounded S) (hS : MeasurableSet S) (t : ℝ) :
    volume.real (Φ t '' S) = exp (c * t) * volume.real S := by
  have h1 : ∀ s, HasDerivAt (fun s => volume.real (Φ s '' S))
      (c * volume.real (Φ s '' S)) s := by
    intro s
    refine (flow_volume hc hv h hb hS s).congr_deriv ?_
    simp only [hd, setIntegral_const, smul_eq_mul]
    ring
  have h2 : ∀ s, HasDerivAt
      (fun s => exp (-(c * s)) * volume.real (Φ s '' S)) 0 s := by
    intro s
    have h3 := (((hasDerivAt_id s).const_mul c).neg.exp).mul (h1 s)
    refine h3.congr_deriv ?_
    simp
    ring
  have h4 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
    (fun s => (h2 s).deriv) t 0
  have h5 : Φ 0 = id := funext h.start
  simp only [mul_zero, neg_zero, exp_zero, one_mul, h5, image_id] at h4
  rw [← h4, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- **Volumes stay exactly when the divergence is zero.** -/
theorem flow_keeps_volume (hc : ContDiff ℝ 1 v) (hv : LipschitzWith K v)
    (h : IsFlow v Φ) :
    (∀ S : Set (Fin n → ℝ), Bornology.IsBounded S → MeasurableSet S →
      ∀ t, volume.real (Φ t '' S) = volume.real S) ↔ ∀ x, dvg v x = 0 := by
  constructor
  · intro H x
    -- the integral of the divergence over every ball is `0`
    have h1 : ∀ ρ : ℝ, ∫ y in Metric.ball x ρ, dvg v y = 0 := by
      intro ρ
      have h2 := flow_volume hc hv h (Metric.isBounded_ball (x := x) (r := ρ))
        measurableSet_ball 0
      have h3 : Φ 0 = id := funext h.start
      rw [h3, image_id] at h2
      have h4 : (fun s => volume.real (Φ s '' Metric.ball x ρ)) =
          fun _ => volume.real (Metric.ball x ρ) :=
        funext fun s => H _ Metric.isBounded_ball measurableSet_ball s
      rw [h4] at h2
      exact h2.unique (hasDerivAt_const 0 _)
    have hcont := dvg_cont hc
    have hint : ∀ ρ : ℝ, IntegrableOn (dvg v) (Metric.ball x ρ) := fun ρ =>
      (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall x ρ)).mono_set Metric.ball_subset_closedBall
    by_contra hne
    have key : ∀ (f : (Fin n → ℝ) → ℝ), Continuous f →
        (∀ ρ : ℝ, IntegrableOn f (Metric.ball x ρ)) →
        (∀ ρ : ℝ, ∫ y in Metric.ball x ρ, f y = 0) → ¬ 0 < f x := by
      intro f hf hfi hf0 hpos
      obtain ⟨ρ, hρ, H1⟩ := Metric.continuousAt_iff.1 hf.continuousAt
        (f x / 2) (half_pos hpos)
      have h2 : ∀ y ∈ Metric.ball x ρ, f x / 2 ≤ f y := by
        intro y hy
        have h3 := H1 hy
        rw [Real.dist_eq, abs_lt] at h3
        linarith [h3.1]
      have h3 := setIntegral_ge_of_const_le measurableSet_ball
        (Metric.isBounded_ball.measure_lt_top.ne) h2 (hfi ρ)
      rw [hf0 ρ, smul_eq_mul] at h3
      have h4 : 0 < volume.real (Metric.ball x ρ) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x hρ).ne'
          (Metric.isBounded_ball.measure_lt_top.ne)
      nlinarith
    rcases lt_or_gt_of_ne hne with h5 | h5
    · refine key (fun y => -dvg v y) hcont.neg (fun ρ => (hint ρ).neg)
        (fun ρ => ?_) (neg_pos.2 h5)
      rw [integral_neg, h1 ρ, neg_zero]
    · exact key _ hcont hint h1 h5
  · intro hd S hb hS t
    rw [flow_const_div hc hv h hd hb hS t, zero_mul, exp_zero, one_mul]

/-- The divergence of a linear field is the trace of its matrix. -/
theorem dvg_linear (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dvg (fun y => A.mulVec y) x = A.trace := by
  have h := (IntroMatrices.near_identity_jacobian (J := A) (x := x)
    (v := fun y => A.mulVec y)
    (LinearMap.toContinuousLinearMap A.mulVecLin).hasFDerivAt).2.1
  exact h.symm

end Flow

/-- **The pendulum with friction**, `q' = p`, `p' = -sin q - cp`. The
divergence of the field is `-c` everywhere, so every area of the plane of
states shrinks as `e^{-ct}`; without friction it stays, although the figure is
bent and stretched. -/
theorem pendulum_area (c : ℝ) {Φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ}
    (h : IsFlow (fun x => ![x 1, -sin (x 0) - c * x 1]) Φ)
    {S : Set (Fin 2 → ℝ)} (hb : Bornology.IsBounded S) (hS : MeasurableSet S)
    (t : ℝ) : volume.real (Φ t '' S) = exp (-c * t) * volume.real S := by
  have hc : ContDiff ℝ 1
      fun x : Fin 2 → ℝ => ![x 1, -sin (x 0) - c * x 1] := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
  have hv : LipschitzWith (Real.toNNReal (1 + |c|))
      fun x : Fin 2 → ℝ => ![x 1, -sin (x 0) - c * x 1] := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have h0 : dist (x 0) (y 0) ≤ dist x y := dist_le_pi_dist x y 0
    have h1 : dist (x 1) (y 1) ≤ dist x y := dist_le_pi_dist x y 1
    have hd := dist_nonneg (x := x) (y := y)
    have hg := abs_nonneg c
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      nlinarith [mul_nonneg hg hd]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h2 : dist (sin (x 0)) (sin (y 0)) ≤ dist (x 0) (y 0) := by
        rw [Real.dist_eq, Real.dist_eq]
        exact abs_sin_sub_sin_le _ _
      rw [Real.dist_eq] at h0 h1 h2 ⊢
      have e : -sin (x 0) - c * x 1 - (-sin (y 0) - c * y 1) =
          -(sin (x 0) - sin (y 0)) - c * (x 1 - y 1) := by ring
      rw [e]
      have h3 := abs_sub (-(sin (x 0) - sin (y 0))) (c * (x 1 - y 1))
      rw [abs_neg, abs_mul] at h3
      rw [Real.dist_eq] at h2
      nlinarith [mul_le_mul_of_nonneg_left h1 hg]
  refine flow_const_div hc hv h (fun x => ?_) hb hS t
  have h1 : HasDerivAt (fun s : ℝ => -sin (x 0) - c * s) (-c) (x 1) := by
    simpa using ((hasDerivAt_id (x 1)).const_mul c).const_sub (-sin (x 0))
  simp only [dvg, Fin.sum_univ_two]
  simp [h1.deriv]

/-- **Worked example: a rectangle in a flow.** The field `v = (sin x, y)` has
the divergence `cos x + 1`. The rectangle `0 ≤ x ≤ π/2`, `0 ≤ y ≤ 1` begins to
grow with the speed `1 + π/2`. A check: at the time `t` it is the rectangle
with the sides `2 arctan eᵗ` and `eᵗ`, because these two numbers move with the
velocities `sin x` and `y`; the derivative of the area at `0` is the same. -/
theorem flow_rectangle {Φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ}
    (h : IsFlow (fun x => ![sin (x 0), x 1]) Φ) :
    HasDerivAt (fun t => volume.real (Φ t '' Icc ![0, 0] ![π / 2, 1]))
      (1 + π / 2) 0 ∧
    (∀ t, HasDerivAt (fun t => 2 * arctan (exp t))
      (sin (2 * arctan (exp t))) t) ∧
    2 * arctan (exp 0) = π / 2 ∧
    HasDerivAt (fun t => 2 * arctan (exp t) * exp t) (1 + π / 2) 0 := by
  have hc : ContDiff ℝ 1 fun x : Fin 2 → ℝ => ![sin (x 0), x 1] := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
  have hv : LipschitzWith 1 fun x : Fin 2 → ℝ => ![sin (x 0), x 1] := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine le_trans ?_ (dist_le_pi_dist x y 0)
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sin_sub_sin_le _ _
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact dist_le_pi_dist x y 1
  have hpi := pi_pos
  have hs : ∀ t, HasDerivAt (fun t => 2 * arctan (exp t))
      (sin (2 * arctan (exp t))) t := by
    intro t
    refine (((Real.hasDerivAt_exp t).arctan).const_mul 2).congr_deriv ?_
    have h1 : 0 < 1 + exp t ^ 2 := by positivity
    have h2 : √(1 + exp t ^ 2) ^ 2 = 1 + exp t ^ 2 := Real.sq_sqrt h1.le
    have h3 : √(1 + exp t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    rw [sin_two_mul, sin_arctan, cos_arctan]
    field_simp
    rw [h2]
  have h0 : 2 * arctan (exp 0) = π / 2 := by
    rw [exp_zero, arctan_one]
    ring
  refine ⟨?_, hs, h0, ?_⟩
  · have h1 := flow_volume hc hv h (S := Icc ![0, 0] ![π / 2, 1])
      (isCompact_Icc.isBounded) measurableSet_Icc 0
    have h2 : Φ 0 '' Icc ![0, 0] ![π / 2, 1] = Icc ![0, 0] ![π / 2, 1] := by
      have : Φ 0 = id := funext h.start
      rw [this, image_id]
    refine h1.congr_deriv ?_
    rw [h2]
    have h3 : ∀ x : Fin 2 → ℝ,
        dvg (fun x => ![sin (x 0), x 1]) x = cos (x 0) + 1 := by
      intro x
      simp only [dvg, Fin.sum_univ_two]
      simp
    have h4 : Icc ![0, 0] ![π / 2, 1] =
        (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
          (Icc 0 (π / 2) ×ˢ Icc 0 1) := by
      ext x
      simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, mem_preimage,
        mem_prod, MeasurableEquiv.finTwoArrow_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      tauto
    have h5 := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _)
      (fun p : ℝ × ℝ => cos p.1 + 1) (Icc 0 (π / 2) ×ˢ Icc 0 1)
    simp only [h3]
    rw [h4]
    refine Eq.trans h5 ?_
    rw [(fubini (f := fun p => cos p.1 + 1) (by positivity) zero_le_one
        (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          (Continuous.continuousOn (by fun_prop)))).1]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  · refine ((hs 0).mul (Real.hasDerivAt_exp 0)).congr_deriv ?_
    rw [h0, sin_pi_div_two, exp_zero]
    ring

/-- **Hamilton's field** with `n` degrees of freedom. The first `n` of the
`2n` coordinates are the positions `q i`, the others are the momenta `p i`,
and `q i' = ∂H/∂p i`, `p i' = -∂H/∂q i`. -/
noncomputable def hamField {n : ℕ} (H : (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  Fin.addCases (fun i => fderiv ℝ H x (Pi.single (Fin.natAdd n i) 1))
    fun i => -fderiv ℝ H x (Pi.single (Fin.castAdd n i) 1)

private lemma hamField_smooth {n : ℕ} {H : (Fin (n + n) → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) : ContDiff ℝ 1 (hamField H) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  rw [contDiff_pi]
  refine Fin.addCases (fun i => ?_) fun i => ?_
  · simp only [hamField, Fin.addCases_left]
    exact h1.clm_apply contDiff_const
  · simp only [hamField, Fin.addCases_right]
    exact (h1.clm_apply contDiff_const).neg

/-- The mixed derivatives of `H` are equal, so the divergence is `0`. -/
private lemma hamField_dvg {n : ℕ} {H : (Fin (n + n) → ℝ) → ℝ}
    (hH : ContDiff ℝ 2 H) (x : Fin (n + n) → ℝ) : dvg (hamField H) x = 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have h2 : ∀ (i : Fin (n + n)) (w : Fin (n + n) → ℝ), HasDerivAt
      (fun s => fderiv ℝ H (Function.update x i s) w)
      (fderiv ℝ (fderiv ℝ H) x (Pi.single i 1) w) (x i) := by
    intro i w
    have h3 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x)
        (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact (h1.differentiable one_ne_zero x).hasFDerivAt
    have h4 := h3.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
    exact h4.clm_apply (hasDerivAt_const (x i) w) |>.congr_deriv (by simp)
  rw [dvg, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [hamField, Fin.addCases_left, Fin.addCases_right]
  rw [(h2 _ _).deriv, ((h2 _ _).fun_neg).deriv,
    (hH.contDiffAt.isSymmSndFDerivAt (by simp))
      (Pi.single (Fin.castAdd n i) 1)]
  ring

/-- **Liouville's theorem.** Let the energy `H` of a system with `n` degrees
of freedom be twice continuously differentiable, and let Hamilton's field
satisfy Lipschitz's condition. Its divergence is `0`, because the mixed
derivatives of `H` are equal; so its flow keeps every volume in the space of
the positions and momenta. -/
theorem liouville {n : ℕ} {H : (Fin (n + n) → ℝ) → ℝ} (hH : ContDiff ℝ 2 H)
    (hv : LipschitzWith K (hamField H))
    {Φ : ℝ → (Fin (n + n) → ℝ) → Fin (n + n) → ℝ}
    (h : IsFlow (hamField H) Φ) {S : Set (Fin (n + n) → ℝ)}
    (hb : Bornology.IsBounded S) (hS : MeasurableSet S) (t : ℝ) :
    volume.real (Φ t '' S) = volume.real S :=
  (flow_keeps_volume (hamField_smooth hH) hv h).2 (hamField_dvg hH) S hb hS t

/-- **In dimension one** the theorem is the formula of Newton and Leibniz: the
ends `a`, `b` of an interval that move with the velocities `v(a)`, `v(b)` give
the length `b - a` the speed `v(b) - v(a)`, the integral of `v'`. -/
theorem flow_one_dim {v v' a b : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x)
    (hc : Continuous v') (ha : ∀ t, HasDerivAt a (v (a t)) t)
    (hb : ∀ t, HasDerivAt b (v (b t)) t) (t : ℝ) :
    HasDerivAt (fun s => b s - a s) (∫ x in a t..b t, v' x) t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x)
    (hc.intervalIntegrable _ _)]
  exact (hb t).sub (ha t)

/-! ## 3. Coordinates that fit the region -/

/-- The three coordinates of a point of space, as functions. -/
private noncomputable def e₃ : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- The linear map of space with the `3 × 3` matrix `A`. -/
noncomputable def spaceMap (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (A 0 0 • x + A 0 1 • y + A 0 2 • z).prod
    ((A 1 0 • x + A 1 1 • y + A 1 2 • z).prod
      (A 2 0 • x + A 2 1 • y + A 2 2 • z))

private lemma spaceMap_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (spaceMap A).det = A.det := by
  have h : ((spaceMap A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) :
      ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) =
      (e₃.symm : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ Matrix.toLin' A ∘ₗ
        (e₃ : ℝ × ℝ × ℝ →ₗ[ℝ] (Fin 3 → ℝ)) := by
    refine LinearMap.ext fun p => ?_
    simp [spaceMap, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [ContinuousLinearMap.det, h]
  have := LinearMap.det_conj (Matrix.toLin' A) e₃.symm
  simp only [LinearEquiv.symm_symm] at this
  rw [this, Matrix.toLin'_apply', Matrix.det_mulVecLin]

private instance : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Spherical coordinates: distance `r` from the origin, angle `θ` from the
axis `z`, angle `φ` around the axis. -/
noncomputable def sph (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * sin q.2.1 * cos q.2.2, q.1 * sin q.2.1 * sin q.2.2, q.1 * cos q.2.1)

/-- Cylindrical coordinates: distance `r` from the axis `z`, angle `φ` around
the axis, height `z`. -/
noncomputable def cyl (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * cos q.2.1, q.1 * sin q.2.1, q.2.2)

/-- **The determinant `r² sin θ`.** Spherical coordinates are differentiable
with the matrix of partial derivatives written here, and its determinant is
`r² sin θ`. -/
theorem spherical_det (r θ φ : ℝ) :
    HasFDerivAt sph (spaceMap
      !![sin θ * cos φ, r * cos θ * cos φ, -(r * sin θ * sin φ);
         sin θ * sin φ, r * cos θ * sin φ, r * sin θ * cos φ;
         cos θ, -(r * sin θ), 0]) (r, θ, φ) ∧
    !![sin θ * cos φ, r * cos θ * cos φ, -(r * sin θ * sin φ);
       sin θ * sin φ, r * cos θ * sin φ, r * sin θ * cos φ;
       cos θ, -(r * sin θ), 0].det = r ^ 2 * sin θ := by
  constructor
  · have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (r, θ, φ) := hasFDerivAt_fst
    have hθ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (r, θ, φ) :=
      hasFDerivAt_fst.comp (r, θ, φ) hasFDerivAt_snd
    have hφ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (r, θ, φ) :=
      hasFDerivAt_snd.comp (r, θ, φ) hasFDerivAt_snd
    have h1 := (hr.mul hθ.sin).mul hφ.cos
    have h2 := (hr.mul hθ.sin).mul hφ.sin
    have h3 := hr.mul hθ.cos
    have h := h1.prodMk (h2.prodMk h3)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [spaceMap]
    simp
    refine ⟨by ring, by ring, by ring⟩
  · rw [Matrix.det_fin_three]
    simp
    have h1 := sin_sq_add_cos_sq θ
    have h2 := sin_sq_add_cos_sq φ
    linear_combination (r ^ 2 * sin θ * (cos θ ^ 2 + sin θ ^ 2)) * h2 +
      r ^ 2 * sin θ * h1

/-- The box of the three spherical coordinates: `r > 0`, `0 < θ < π`,
`-π < φ < π`. -/
noncomputable def sphBox : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 π ×ˢ Ioo (-π) π

private lemma sphBox_measurable : MeasurableSet sphBox :=
  measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma sph_injOn : InjOn sph sphBox := by
  rintro ⟨r, θ, φ⟩ ⟨hr, hθ, hφ⟩ ⟨r', θ', φ'⟩ ⟨hr', hθ', hφ'⟩ h
  simp only [sph, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs := mul_pos hr (sin_pos_of_mem_Ioo hθ)
  have hs' := mul_pos hr' (sin_pos_of_mem_Ioo hθ')
  have e1 : (r * sin θ, φ) = (r' * sin θ', φ') :=
    polarCoord.symm.injOn (show (r * sin θ, φ) ∈ polarCoord.target from
      ⟨hs, hφ⟩) (show (r' * sin θ', φ') ∈ polarCoord.target from ⟨hs', hφ'⟩)
      (by simp only [polarCoord_symm_apply, Prod.mk.injEq]; exact ⟨h1, h2⟩)
  simp only [Prod.mk.injEq] at e1
  have hw : ∀ {t : ℝ}, t ∈ Ioo 0 π → t ∈ Ioo (-π) π := fun ht =>
    ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have e2 : (r, θ) = (r', θ') :=
    polarCoord.symm.injOn (show (r, θ) ∈ polarCoord.target from ⟨hr, hw hθ⟩)
      (show (r', θ') ∈ polarCoord.target from ⟨hr', hw hθ'⟩)
      (by simp only [polarCoord_symm_apply, Prod.mk.injEq]; exact ⟨h3, e1.1⟩)
  simp only [Prod.mk.injEq] at e2
  rw [e2.1, e2.2, e1.2]

private lemma sph_image {p : ℝ × ℝ × ℝ} (hp : p.2.1 ≠ 0) :
    p ∈ sph '' sphBox := by
  obtain ⟨x, y, z⟩ := p
  have h1 : (x, y) ∈ polarCoord.source := Or.inr hp
  obtain ⟨hs, hφ⟩ := polarCoord.map_source h1
  have e1 := polarCoord.left_inv h1
  rcases hq1 : polarCoord (x, y) with ⟨s, φ⟩
  rw [hq1] at hs hφ e1
  simp only [polarCoord_symm_apply, Prod.mk.injEq] at e1
  have hs : 0 < s := hs
  have h2 : (z, s) ∈ polarCoord.source := Or.inr hs.ne'
  obtain ⟨hr, hθ⟩ := polarCoord.map_source h2
  have e2 := polarCoord.left_inv h2
  rcases hq2 : polarCoord (z, s) with ⟨r, θ⟩
  rw [hq2] at hr hθ e2
  simp only [polarCoord_symm_apply, Prod.mk.injEq] at e2
  have hr : 0 < r := hr
  have hθ : θ ∈ Ioo (-π) π := hθ
  have hsin : 0 < sin θ := by
    have : 0 < r * sin θ := e2.2 ▸ hs
    exact (mul_pos_iff_of_pos_left hr).1 this
  have hθ0 : 0 < θ := by
    by_contra h
    have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hθ.1.le
    linarith
  refine ⟨(r, θ, φ), ⟨hr, ⟨hθ0, hθ.2⟩, hφ⟩, ?_⟩
  simp only [sph, Prod.mk.injEq]
  exact ⟨by rw [e2.2, e1.1], by rw [e2.2, e1.2], e2.1⟩

private lemma plane_null : volume {p : ℝ × ℝ × ℝ | p.2.1 = 0} = 0 := by
  have h : {p : ℝ × ℝ × ℝ | p.2.1 = 0} = univ ×ˢ ({0} ×ˢ univ) := by
    ext p; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, zero_mul, mul_zero]

private lemma sph_image_ae : sph '' sphBox =ᵐ[volume] univ := by
  rw [ae_eq_univ]
  refine measure_mono_null (fun p hp => ?_) plane_null
  by_contra h
  exact hp (sph_image h)

/-- **Spherical coordinates in an integral.** For every function `f` on the
space, with the factor `r² sin θ`. -/
theorem spherical_integral (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ p, f p = ∫ q in sphBox, q.1 ^ 2 * sin q.2.1 * f (sph q) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set sph_image_ae,
    integral_image_eq_integral_abs_det_fderiv_smul volume sphBox_measurable
      (fun q _ => ((spherical_det q.1 q.2.1 q.2.2).1).hasFDerivWithinAt)
      sph_injOn]
  refine setIntegral_congr_fun sphBox_measurable fun q hq => ?_
  rw [spaceMap_det, (spherical_det q.1 q.2.1 q.2.2).2, smul_eq_mul,
    abs_of_nonneg]
  have := (sin_pos_of_mem_Ioo hq.2.1).le
  positivity

/-- Both sides of the formula exist together. -/
theorem spherical_integrable (f : ℝ × ℝ × ℝ → ℝ) :
    Integrable f ↔
      IntegrableOn (fun q => q.1 ^ 2 * sin q.2.1 * f (sph q)) sphBox := by
  rw [← integrableOn_univ, ← integrableOn_congr_set_ae sph_image_ae,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      sphBox_measurable
      (fun q _ => ((spherical_det q.1 q.2.1 q.2.2).1).hasFDerivWithinAt)
      sph_injOn]
  refine integrableOn_congr_fun (fun q hq => ?_) sphBox_measurable
  rw [spaceMap_det, (spherical_det q.1 q.2.1 q.2.2).2, smul_eq_mul,
    abs_of_nonneg]
  have := (sin_pos_of_mem_Ioo hq.2.1).le
  positivity

private lemma sphBox_eq : (volume : Measure (ℝ × ℝ × ℝ)).restrict sphBox =
    (volume.restrict (Ioi (0 : ℝ))).prod
      ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo (-π) π))) := by
  rw [sphBox, Measure.volume_eq_prod, Measure.volume_eq_prod,
    Measure.prod_restrict, Measure.prod_restrict]

private lemma sin_total : ∫ θ in Ioo 0 π, sin θ = 2 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le, integral_sin]
  norm_num

/-- **A function of the distance only.** The integral of `g(‖p‖)` over the
space is `4π ∫₀^∞ r² g(r) dr`: spheres of the area `4πr²`. -/
theorem radial_integral (g : ℝ → ℝ) :
    ∫ p : ℝ × ℝ × ℝ, g √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) =
      4 * π * ∫ r in Ioi 0, r ^ 2 * g r := by
  rw [spherical_integral]
  have h : ∀ q ∈ sphBox, q.1 ^ 2 * sin q.2.1 *
      g √((sph q).1 ^ 2 + (sph q).2.1 ^ 2 + (sph q).2.2 ^ 2) =
      (q.1 ^ 2 * g q.1) * (sin q.2.1 * 1) := by
    intro q hq
    have h1 : (sph q).1 ^ 2 + (sph q).2.1 ^ 2 + (sph q).2.2 ^ 2 =
        q.1 ^ 2 := by
      simp only [sph]
      have h2 := sin_sq_add_cos_sq q.2.1
      have h3 := sin_sq_add_cos_sq q.2.2
      linear_combination q.1 ^ 2 * sin q.2.1 ^ 2 * h3 + q.1 ^ 2 * h2
    rw [h1, Real.sqrt_sq (le_of_lt hq.1)]
    ring
  rw [setIntegral_congr_fun sphBox_measurable h, sphBox_eq,
    integral_prod_mul (fun r => r ^ 2 * g r) (fun q : ℝ × ℝ => sin q.1 * 1),
    integral_prod_mul (fun θ => sin θ) (fun _ : ℝ => (1 : ℝ)), sin_total,
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [smul_eq_mul]
  ring

/-! ### Polar and cylindrical coordinates -/

/-- **Polar coordinates in an integral.** For every function `f` on the
plane, with the factor `r`. -/
theorem polar_integral (f : ℝ × ℝ → ℝ) :
    ∫ p, f p = ∫ q in Ioi 0 ×ˢ Ioo (-π) π,
      q.1 * f (q.1 * cos q.2, q.1 * sin q.2) :=
  (integral_comp_polarCoord_symm f).symm

private lemma polarBox_eq : (volume : Measure (ℝ × ℝ)).restrict
    (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
    (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- A function of the distance from the origin of the plane: circles of the
length `2πr`. -/
theorem polar_radial (g : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, g √(p.1 ^ 2 + p.2 ^ 2) = 2 * π * ∫ r in Ioi 0, r * g r := by
  rw [polar_integral]
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have h : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π, q.1 *
      g √((q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2) =
      (q.1 * g q.1) * (1 : ℝ) := by
    intro q hq
    have h1 : (q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2 = q.1 ^ 2 := by
      have h3 := sin_sq_add_cos_sq q.2
      linear_combination q.1 ^ 2 * h3
    rw [h1, Real.sqrt_sq (le_of_lt hq.1), mul_one]
  rw [setIntegral_congr_fun hm h, polarBox_eq,
    integral_prod_mul (fun r => r * g r) (fun _ : ℝ => (1 : ℝ)),
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [smul_eq_mul]
  ring

/-- **The determinant `r` of cylindrical coordinates.** -/
theorem cylinder_det (r φ z : ℝ) :
    HasFDerivAt cyl (spaceMap
      !![cos φ, -(r * sin φ), 0; sin φ, r * cos φ, 0; 0, 0, 1]) (r, φ, z) ∧
    !![cos φ, -(r * sin φ), 0; sin φ, r * cos φ, 0; 0, 0, 1].det = r := by
  constructor
  · have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (r, φ, z) := hasFDerivAt_fst
    have hφ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (r, φ, z) :=
      hasFDerivAt_fst.comp (r, φ, z) hasFDerivAt_snd
    have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (r, φ, z) :=
      hasFDerivAt_snd.comp (r, φ, z) hasFDerivAt_snd
    have h := (hr.mul hφ.cos).prodMk ((hr.mul hφ.sin).prodMk hz)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [spaceMap]
    simp
    refine ⟨by ring, by ring⟩
  · rw [Matrix.det_fin_three]
    simp
    linear_combination r * sin_sq_add_cos_sq φ

/-- The box of the cylindrical coordinates: `r > 0`, `-π < φ < π`, `z`
arbitrary. -/
noncomputable def cylBox : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-π) π ×ˢ univ

private lemma cylBox_measurable : MeasurableSet cylBox :=
  measurableSet_Ioi.prod (measurableSet_Ioo.prod MeasurableSet.univ)

private lemma cyl_injOn : InjOn cyl cylBox := by
  rintro ⟨r, φ, z⟩ ⟨hr, hφ, -⟩ ⟨r', φ', z'⟩ ⟨hr', hφ', -⟩ h
  simp only [cyl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (r, φ) = (r', φ') :=
    polarCoord.symm.injOn (show (r, φ) ∈ polarCoord.target from
      ⟨hr, hφ⟩) (show (r', φ') ∈ polarCoord.target from ⟨hr', hφ'⟩)
      (by simp only [polarCoord_symm_apply, Prod.mk.injEq]; exact ⟨h1, h2⟩)
  simp only [Prod.mk.injEq] at e1
  rw [e1.1, e1.2, h3]

private lemma cyl_image_ae : cyl '' cylBox =ᵐ[volume] univ := by
  rw [ae_eq_univ]
  refine measure_mono_null (fun p hp => ?_) plane_null
  by_contra h
  obtain ⟨x, y, z⟩ := p
  have h1 : (x, y) ∈ polarCoord.source := Or.inr h
  obtain ⟨hs, hφ⟩ := polarCoord.map_source h1
  have e1 := polarCoord.left_inv h1
  rcases hq1 : polarCoord (x, y) with ⟨s, φ⟩
  rw [hq1] at hs hφ e1
  simp only [polarCoord_symm_apply, Prod.mk.injEq] at e1
  exact hp ⟨(s, φ, z), ⟨hs, hφ, mem_univ _⟩, by
    simp only [cyl, Prod.mk.injEq]; exact ⟨e1.1, e1.2, trivial⟩⟩

/-- **Cylindrical coordinates in an integral**, with the factor `r`. -/
theorem cylinder_integral (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ p, f p = ∫ q in cylBox, q.1 * f (cyl q) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set cyl_image_ae,
    integral_image_eq_integral_abs_det_fderiv_smul volume cylBox_measurable
      (fun q _ => ((cylinder_det q.1 q.2.1 q.2.2).1).hasFDerivWithinAt)
      cyl_injOn]
  refine setIntegral_congr_fun cylBox_measurable fun q hq => ?_
  have hr : (0 : ℝ) < q.1 := hq.1
  simp only [spaceMap_det, (cylinder_det q.1 q.2.1 q.2.2).2, smul_eq_mul,
    abs_of_pos hr]

/-! ### Bodies -/

/-- The point `(x, y, z)` as a height `z` and a point `x + iy`. -/
private lemma to_slab : MeasurePreserving
    (fun p : ℝ × ℝ × ℝ => ((p.2.2, ⟨p.1, p.2.1⟩) : ℝ × ℂ)) volume volume := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2))
      volume volume := volume_preserving_prodAssoc.symm
  have h2 : MeasurePreserving (Prod.swap : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ))
      volume volume := Measure.measurePreserving_swap
  have h3 : MeasurePreserving
      (Prod.map id Complex.measurableEquivRealProd.symm
      : ℝ × (ℝ × ℝ) → ℝ × ℂ) volume volume :=
    (MeasurePreserving.id volume).prod
      Complex.volume_preserving_equiv_real_prod.symm
  exact h3.comp (h2.comp h1)

/-- **A body of revolution** around the axis `z`: at the height `z` a disc of
the radius `ρ z`. Its volume is the integral of the areas `π ρ(z)²`. -/
theorem revolution_volume {ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hρ : ContinuousOn ρ (Icc a b)) (h0 : ∀ z ∈ Icc a b, 0 ≤ ρ z) :
    volume.real {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc a b ∧
      p.1 ^ 2 + p.2.1 ^ 2 ≤ ρ p.2.2 ^ 2} = ∫ z in a..b, π * ρ z ^ 2 := by
  have h1 := IntroIntegral.volume_revolution hab hρ h0
  have hs : MeasurableSet {q : ℝ × ℂ | q.1 ∈ Icc a b ∧ ‖q.2‖ ≤ ρ q.1} := by
    have hs : IsClosed (Prod.fst ⁻¹' Icc a b : Set (ℝ × ℂ)) :=
      isClosed_Icc.preimage continuous_fst
    have h1 : ContinuousOn (fun q : ℝ × ℂ => ρ q.1) (Prod.fst ⁻¹' Icc a b) :=
      hρ.comp continuousOn_fst fun q hq => hq
    exact (hs.isClosed_le continuousOn_snd.norm h1).measurableSet
  have h2 := to_slab.measure_preimage hs.nullMeasurableSet
  have h3 : (fun p : ℝ × ℝ × ℝ => ((p.2.2, ⟨p.1, p.2.1⟩) : ℝ × ℂ)) ⁻¹'
      {q : ℝ × ℂ | q.1 ∈ Icc a b ∧ ‖q.2‖ ≤ ρ q.1} =
      {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc a b ∧
        p.1 ^ 2 + p.2.1 ^ 2 ≤ ρ p.2.2 ^ 2} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq]
    refine and_congr_right fun hz => ?_
    rw [← abs_of_nonneg (norm_nonneg _), ← sq_le_sq₀ (abs_nonneg _) (h0 _ hz),
      sq_abs, Complex.sq_norm, Complex.normSq_mk]
    simp only [sq]
  rw [h3, h1] at h2
  rw [Measure.real, h2, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hab fun z hz => by positivity

/-- **Worked example.** The body between the paraboloid `z = x² + y²` and the
plane `z = 1` has the volume `π/2`: half of the cylinder around it. -/
theorem paraboloid_volume :
    volume.real {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ p.2.2 ∧ p.2.2 ≤ 1} =
      π / 2 ∧
    volume.real {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ^ 2} = π ∧
    2 * π * ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) = π / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := revolution_volume (ρ := fun z => √z) (a := 0) (b := 1)
      zero_le_one (by fun_prop) fun z _ => Real.sqrt_nonneg z
    have hs : {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1 ∧
        p.1 ^ 2 + p.2.1 ^ 2 ≤ √p.2.2 ^ 2} =
        {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ p.2.2 ∧ p.2.2 ≤ 1} := by
      ext p
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [Real.sq_sqrt h1] at h3
        exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩
        have h3 : 0 ≤ p.2.2 := le_trans (by positivity) h1
        rw [Real.sq_sqrt h3]
        exact ⟨⟨h3, h2⟩, h1⟩
    rw [← hs, h]
    have h2 : ∀ z ∈ uIcc (0 : ℝ) 1, π * √z ^ 2 = π * z := by
      intro z hz
      rw [uIcc_of_le zero_le_one] at hz
      rw [Real.sq_sqrt hz.1]
    rw [intervalIntegral.integral_congr h2,
      intervalIntegral.integral_const_mul,
      integral_id]
    ring
  · have h := revolution_volume (ρ := fun _ => 1) (a := 0) (b := 1)
      zero_le_one (by fun_prop) fun z _ => zero_le_one
    rw [h]
    simp
  · have h : ∀ r ∈ uIcc (0 : ℝ) 1, r * (1 - r ^ 2) = r - r ^ 3 := by
      intro r _
      ring
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
      integral_pow]
    norm_num
    ring

/-- The point of the plane with the polar coordinates `(r, φ)`. -/
noncomputable def pol (q : ℝ × ℝ) : ℝ × ℝ := (q.1 * cos q.2, q.1 * sin q.2)

/-- **The determinant `r` of polar coordinates.** -/
theorem polar_det (r φ : ℝ) :
    HasFDerivAt pol (planeMap (cos φ) (-(r * sin φ)) (sin φ) (r * cos φ))
      (r, φ) ∧
    !![cos φ, -(r * sin φ); sin φ, r * cos φ].det = r := by
  constructor
  · have hr : HasFDerivAt (fun q : ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) := hasFDerivAt_fst
    have hφ : HasFDerivAt (fun q : ℝ × ℝ => q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, φ) := hasFDerivAt_snd
    refine ((hr.mul hφ.cos).prodMk (hr.mul hφ.sin)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [planeMap]
    simp
    exact ⟨by ring, by ring⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination r * sin_sq_add_cos_sq φ

private lemma pol_injOn (α : ℝ) :
    InjOn pol (Ioi 0 ×ˢ Ioo α (α + 2 * π)) := by
  rintro ⟨r, φ⟩ ⟨hr, hφ⟩ ⟨r', φ'⟩ ⟨hr', hφ'⟩ h
  simp only [pol, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hr : 0 < r := hr
  have hr' : 0 < r' := hr'
  have e1 : r = r' := by
    have h3 := sin_sq_add_cos_sq φ
    have h4 := sin_sq_add_cos_sq φ'
    have h5 : r ^ 2 = r' ^ 2 := by
      have h6 : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 =
          (r' * cos φ') ^ 2 + (r' * sin φ') ^ 2 := by rw [h1, h2]
      linear_combination h6 - r ^ 2 * h3 + r' ^ 2 * h4
    exact (sq_eq_sq₀ hr.le hr'.le).1 h5
  subst e1
  have h3 : cos φ = cos φ' := mul_left_cancel₀ hr.ne' h1
  have h4 : sin φ = sin φ' := mul_left_cancel₀ hr.ne' h2
  have h5 : cos (φ - φ') = 1 := by
    rw [cos_sub, h3, h4]
    linear_combination sin_sq_add_cos_sq φ'
  have hφ1 : φ ∈ Ioo α (α + 2 * π) := hφ
  have hφ2 : φ' ∈ Ioo α (α + 2 * π) := hφ'
  have h6 := (cos_eq_one_iff_of_lt_of_lt
    (by linarith [hφ1.1, hφ2.2]) (by linarith [hφ1.2, hφ2.1])).1 h5
  rw [sub_eq_zero.1 h6]

/-- **A region in polar coordinates.** Let `U` be a measurable set of pairs
`(r, φ)` with `r > 0` and `φ` in an open interval of the length `2π`. Then an
integral over the region that `U` describes is an integral over `U` with the
factor `r`. -/
theorem polar_region {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) {α : ℝ}
    (h : U ⊆ Ioi 0 ×ˢ Ioo α (α + 2 * π)) (f : ℝ × ℝ → ℝ) :
    ∫ p in pol '' U, f p = ∫ q in U, q.1 * f (pol q) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun q _ => (polar_det q.1 q.2).1.hasFDerivWithinAt)
    ((pol_injOn α).mono h)]
  refine setIntegral_congr_fun hU fun q hq => ?_
  have hr : (0 : ℝ) < q.1 := (h hq).1
  have hd := (polar_det q.1 q.2).2
  rw [Matrix.det_fin_two_of] at hd
  simp only [planeMap_det, hd, smul_eq_mul, abs_of_pos hr]

/-- **A cell of the polar grid.** Between the radii `r₁ < r₂` and the rays
`φ₁ < φ₂` lies the area `r Δr Δφ`, where `r` is the mean of the two radii. -/
theorem polar_cell {r₁ r₂ φ₁ φ₂ : ℝ} (h0 : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hφ : φ₁ ≤ φ₂) (h : φ₂ ≤ φ₁ + 2 * π) :
    volume.real (pol '' (Ioo r₁ r₂ ×ˢ Ioo φ₁ φ₂)) =
      (r₁ + r₂) / 2 * ((r₂ - r₁) * (φ₂ - φ₁)) := by
  have hm : MeasurableSet (Ioo r₁ r₂ ×ˢ Ioo φ₁ φ₂) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo r₁ r₂ ×ˢ Ioo φ₁ φ₂ ⊆ Ioi 0 ×ˢ Ioo φ₁ (φ₁ + 2 * π) :=
    prod_mono (fun r hr => h0.trans_lt hr.1) (Ioo_subset_Ioo_right h)
  have h1 := polar_region hm hsub fun _ => 1
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  have h2 : ∀ q ∈ Ioo r₁ r₂ ×ˢ Ioo φ₁ φ₂, q.1 * (1 : ℝ) = id q.1 * 1 :=
    fun q _ => rfl
  rw [h1, setIntegral_congr_fun hm h2, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_mul (fun r => id r)
      (fun _ : ℝ => (1 : ℝ)), setIntegral_const,
    Real.volume_real_Ioo_of_le hφ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr]
  simp only [id, integral_id, smul_eq_mul]
  ring

/-- **Worked example**: two pieces between the rays at `30°` and `60°`, both
with `Δr = 0.5`, one from `r = 1`, the other from `r = 2`. The rectangle of
the numbers `r`, `φ` has the area `0.2618`; the pieces have this area times
the mean radii `1.25` and `2.25`. -/
theorem polar_example :
    volume.real (pol '' (Ioo 1 1.5 ×ˢ Ioo (π / 6) (π / 3))) =
      1.25 * (0.5 * (π / 6)) ∧
    volume.real (pol '' (Ioo 2 2.5 ×ˢ Ioo (π / 6) (π / 3))) =
      2.25 * (0.5 * (π / 6)) ∧
    |0.5 * (π / 6) - 0.2618| < 0.00005 ∧
    |1.25 * (0.5 * (π / 6)) - 0.3272| < 0.0001 ∧
    |2.25 * (0.5 * (π / 6)) - 0.5890| < 0.0001 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [polar_cell (by norm_num) (by norm_num) (by linarith) (by linarith)]
    ring
  · rw [polar_cell (by norm_num) (by norm_num) (by linarith) (by linarith)]
    ring
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

/-- A radial function over the disc of radius `R` around the origin. -/
theorem disc_integral (g : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}, g √(p.1 ^ 2 + p.2 ^ 2) =
      2 * π * ∫ r in (0 : ℝ)..R, r * g r := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h := polar_radial ((Iic R).indicator g)
  have h1 : ∀ p : ℝ × ℝ, (Iic R).indicator g √(p.1 ^ 2 + p.2 ^ 2) =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}.indicator
        (fun p => g √(p.1 ^ 2 + p.2 ^ 2)) p := by
    intro p
    simp only [indicator, mem_Iic, mem_ofPred_eq, Real.sqrt_le_left hR]
  have h2 : ∀ r, r * (Iic R).indicator g r =
      (Iic R).indicator (fun r => r * g r) r := by
    intro r
    simp only [indicator]
    split_ifs <;> simp
  simp only [h1, h2] at h
  rw [integral_indicator hm] at h
  rw [h, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    intervalIntegral.integral_of_le hR]

/-- A radial function over the ball of radius `R` around the origin: the sum
over the thin shells of the area `4πr²`. -/
theorem ball_integral (g : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
      g √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) =
      4 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * g r := by
  have hm : MeasurableSet
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h := radial_integral ((Iic R).indicator g)
  have h1 : ∀ p : ℝ × ℝ × ℝ,
      (Iic R).indicator g √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2}.indicator
        (fun p => g √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) p := by
    intro p
    simp only [indicator, mem_Iic, mem_ofPred_eq, Real.sqrt_le_left hR]
  have h2 : ∀ r, r ^ 2 * (Iic R).indicator g r =
      (Iic R).indicator (fun r => r ^ 2 * g r) r := by
    intro r
    simp only [indicator]
    split_ifs <;> simp
  simp only [h1, h2] at h
  rw [integral_indicator hm] at h
  rw [h, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    intervalIntegral.integral_of_le hR]

/-- **The ball** of radius `R` has the volume `4πR³/3`. -/
theorem ball_volume {R : ℝ} (hR : 0 ≤ R) :
    volume.real {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} =
      4 / 3 * π * R ^ 3 := by
  have h := ball_integral (fun _ => 1) hR
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  simp only [mul_one, integral_pow]
  norm_num
  ring

/-- **Archimedes' zone.** On the sphere of radius `R` the ring between the
angles `θ` and `θ + dθ` has the area `2πR² sin θ dθ`. So the part of the
sphere between two parallel planes has the area `2πR` times their distance,
and the whole sphere `4πR²`. -/
theorem sphere_zone (R θ₁ θ₂ : ℝ) :
    ∫ θ in θ₁..θ₂, 2 * π * R ^ 2 * sin θ =
      2 * π * R * (R * cos θ₁ - R * cos θ₂) ∧
    ∫ θ in 0..π, 2 * π * R ^ 2 * sin θ = 4 * π * R ^ 2 := by
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_sin]
    ring
  · rw [intervalIntegral.integral_const_mul, integral_sin]
    norm_num
    ring

/-- **The spherical sector**: the points of the ball whose direction makes an
angle of at most `α` with the axis `z`. Its volume is `2πR³(1 - cos α)/3`. -/
theorem sector_volume {R α : ℝ} (hR : 0 ≤ R) (h0 : 0 ≤ α) (h1 : α ≤ π) :
    volume.real {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) * cos α ≤ p.2.2} =
      2 / 3 * π * R ^ 3 * (1 - cos α) := by
  set S := {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) * cos α ≤ p.2.2} with hS
  have hm : MeasurableSet S := by
    have h1 : IsClosed {p : ℝ × ℝ × ℝ |
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ × ℝ |
        √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) * cos α ≤ p.2.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact (h1.inter h2).measurableSet
  have h := spherical_integral (S.indicator fun _ => 1)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at h
  have h2 : ∀ q ∈ sphBox, q.1 ^ 2 * sin q.2.1 * S.indicator (fun _ => 1)
      (sph q) = (Iic R).indicator (fun r => r ^ 2) q.1 *
        ((Iic α).indicator sin q.2.1 * 1) := by
    rintro ⟨r, θ, φ⟩ ⟨hr, hθ, hφ⟩
    have hr : 0 < r := hr
    have hθ : θ ∈ Ioo 0 π := hθ
    have h3 : (sph (r, θ, φ)).1 ^ 2 + (sph (r, θ, φ)).2.1 ^ 2 +
        (sph (r, θ, φ)).2.2 ^ 2 = r ^ 2 := by
      simp only [sph]
      have h2 := sin_sq_add_cos_sq θ
      have h3 := sin_sq_add_cos_sq φ
      linear_combination r ^ 2 * sin θ ^ 2 * h3 + r ^ 2 * h2
    have h4 : sph (r, θ, φ) ∈ S ↔ r ≤ R ∧ θ ≤ α := by
      rw [hS, mem_ofPred_eq, h3, Real.sqrt_sq hr.le]
      refine and_congr (sq_le_sq₀ hr.le hR) ?_
      simp only [sph]
      rw [mul_le_mul_iff_right₀ hr]
      exact strictAntiOn_cos.le_iff_ge ⟨h0, h1⟩ ⟨hθ.1.le, hθ.2.le⟩
    simp only [indicator, h4, mem_Iic]
    split_ifs with h5 h6 h7 h8 h9 <;> simp_all
  have h5 : ∫ θ in Ioo 0 π, (Iic α).indicator sin θ = 1 - cos α := by
    rw [setIntegral_indicator measurableSet_Iic]
    have h6 : Ioo 0 π ∩ Iic α =ᵐ[volume] Ioc 0 α := by
      have h7 : Ioc 0 π ∩ Iic α = Ioc 0 α := by
        rw [Ioc_inter_Iic, min_eq_right h1]
      rw [← h7]
      exact Ioo_ae_eq_Ioc.inter (EventuallyEqSet.refl _ _)
    rw [setIntegral_congr_set h6, ← intervalIntegral.integral_of_le h0,
      integral_sin, cos_zero]
  have h6 : ∫ r in Ioi 0, (Iic R).indicator (fun r => r ^ 2) r =
      R ^ 3 / 3 := by
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hR, integral_pow]
    norm_num
  rw [h, setIntegral_congr_fun sphBox_measurable h2, sphBox_eq,
    integral_prod_mul (fun r => (Iic R).indicator (fun r => r ^ 2) r)
      (fun q : ℝ × ℝ => (Iic α).indicator sin q.1 * 1),
    integral_prod_mul (fun θ => (Iic α).indicator sin θ)
      (fun _ : ℝ => (1 : ℝ)), h5, h6,
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [smul_eq_mul]
  ring

/-- **The cone** with the vertex at the origin, the height `h` and the base of
radius `R` has the volume `πR²h/3`, a third of its cylinder. -/
theorem cone_volume {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) :
    volume.real {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc 0 h ∧
      p.1 ^ 2 + p.2.1 ^ 2 ≤ (R * p.2.2 / h) ^ 2} = π * R ^ 2 * h / 3 := by
  rw [revolution_volume (ρ := fun z => R * z / h) hh.le (by fun_prop)
    fun z hz => div_nonneg (mul_nonneg hR hz.1) hh.le]
  have h1 : ∀ z ∈ uIcc 0 h, π * (R * z / h) ^ 2 =
      π * R ^ 2 / h ^ 2 * z ^ 2 := fun z _ => by ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
    integral_pow]
  field_simp
  norm_num

/-- **The cap**: the part of the ball of radius `R` above the plane at the
distance `h` from the top. Its volume is `πh²(3R - h)/3`. -/
theorem cap_volume {R h : ℝ} (hh : 0 ≤ h) (hR : h ≤ 2 * R) :
    volume.real {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      R - h ≤ p.2.2} = π * h ^ 2 * (3 * R - h) / 3 := by
  have hR0 : 0 ≤ R := by linarith
  have h1 := revolution_volume (ρ := fun z => √(R ^ 2 - z ^ 2))
    (by linarith : R - h ≤ R) (by fun_prop) fun z _ => Real.sqrt_nonneg _
  have h2 : ∀ z ∈ Icc (R - h) R, 0 ≤ R ^ 2 - z ^ 2 := fun z hz => by
    nlinarith [hz.1, hz.2]
  have hs : {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (R - h) R ∧
      p.1 ^ 2 + p.2.1 ^ 2 ≤ √(R ^ 2 - p.2.2 ^ 2) ^ 2} =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
        R - h ≤ p.2.2} := by
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨h3, h4⟩
      rw [Real.sq_sqrt (h2 _ h3)] at h4
      exact ⟨by linarith, h3.1⟩
    · rintro ⟨h3, h4⟩
      have h5 : p.2.2 ≤ R := by
        have h6 : p.2.2 ^ 2 ≤ R ^ 2 := by
          nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
        exact (abs_le.1 (abs_le_of_sq_le_sq h6 hR0)).2
      refine ⟨⟨h4, h5⟩, ?_⟩
      rw [Real.sq_sqrt (h2 _ ⟨h4, h5⟩)]
      linarith
  rw [← hs, h1]
  have h3 : ∀ z ∈ uIcc (R - h) R, π * √(R ^ 2 - z ^ 2) ^ 2 =
      π * R ^ 2 - π * z ^ 2 := by
    intro z hz
    rw [uIcc_of_le (by linarith)] at hz
    rw [Real.sq_sqrt (h2 z hz)]
    ring
  rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, smul_eq_mul]
  norm_num
  ring

/-- **A check.** The sector is a cone (base `R sin α`, height `R cos α`) with
the cap of the height `R (1 - cos α)` on top. -/
theorem sector_check (R α : ℝ) :
    2 / 3 * π * R ^ 3 * (1 - cos α) =
      π * (R * sin α) ^ 2 * (R * cos α) / 3 +
      π * (R * (1 - cos α)) ^ 2 * (3 * R - R * (1 - cos α)) / 3 := by
  linear_combination -(π * R ^ 3 * cos α / 3) * sin_sq_add_cos_sq α

/-- **The ellipsoid** with the semi-axes `a`, `b`, `c` is the image of the
unit ball under the linear map with the determinant `abc`; its volume is
`4πabc/3`. -/
theorem ellipsoid_volume {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    volume.real {p : ℝ × ℝ × ℝ |
      p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 + p.2.2 ^ 2 / c ^ 2 ≤ 1} =
      4 / 3 * π * (a * b * c) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, 0; 0, b, 0; 0, 0, c] with hA
  have h1 : (spaceMap A : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) ''
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 ^ 2} =
      {p : ℝ × ℝ × ℝ |
        p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 + p.2.2 ^ 2 / c ^ 2 ≤ 1} := by
    ext ⟨x, y, z⟩
    simp only [mem_image, mem_ofPred_eq, one_pow, Prod.exists]
    constructor
    · rintro ⟨u, v, w, h, h2⟩
      simp [spaceMap, hA] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      have e : (a * u) ^ 2 / a ^ 2 + (b * v) ^ 2 / b ^ 2 +
          (c * w) ^ 2 / c ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
        field_simp
      rwa [e]
    · intro h
      refine ⟨x / a, y / b, z / c, by simpa only [div_pow] using h, ?_⟩
      simp [spaceMap, hA]
      exact ⟨by field_simp, by field_simp, by field_simp⟩
  have h2 : LinearMap.det (spaceMap A : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) =
      a * b * c := by
    have := spaceMap_det A
    rw [ContinuousLinearMap.det] at this
    rw [this, hA, Matrix.det_fin_three]
    simp
  rw [← h1, Measure.real, Measure.addHaar_image_linearMap, h2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity)]
  have h3 := ball_volume (R := 1) zero_le_one
  rw [Measure.real] at h3
  rw [h3]
  ring

/-- The area of an ellipse from its equation: for `a > 0` and `ac - b² > 0`
the points with `ax² + 2bxy + cy² ≤ 1` fill the area `π/√(ac - b²)`. A linear
map with the determinant `√(ac - b²)` carries them to the unit disc. -/
theorem ellipse_area {a b c : ℝ} (ha : 0 < a) (h : 0 < a * c - b ^ 2) :
    volume.real {p : ℝ × ℝ |
      a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 ≤ 1} =
      π / √(a * c - b ^ 2) := by
  set s := √a with hs
  set t := √(a * c - b ^ 2) with ht
  have hs0 : 0 < s := Real.sqrt_pos.2 ha
  have ht0 : 0 < t := Real.sqrt_pos.2 h
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
  have ht2 : t ^ 2 = a * c - b ^ 2 := Real.sq_sqrt h.le
  have hd : s * (t / s) - b / s * 0 = t := by field_simp; ring
  have h1 : planeMap s (b / s) 0 (t / s) ⁻¹'
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ^ 2} = {p : ℝ × ℝ |
        a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 ≤ 1} := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_ofPred_eq, planeMap_apply]
    have e : (s * x + b / s * y) ^ 2 + (0 * x + t / s * y) ^ 2 =
        a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
      field_simp
      linear_combination y ^ 2 * ht2 + (x ^ 2 * s ^ 2 - c * y ^ 2) * hs2
    rw [e, one_pow]
  have h2 : volume.real {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (1 : ℝ) ^ 2} =
      π := by
    have h3 := disc_integral (fun _ => 1) zero_le_one
    rw [setIntegral_const, smul_eq_mul, mul_one] at h3
    rw [h3]
    simp only [mul_one, integral_id]
    ring
  have h3 : LinearMap.det (planeMap s (b / s) 0 (t / s) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = t := by
    have := planeMap_det s (b / s) 0 (t / s)
    rw [ContinuousLinearMap.det, hd] at this
    exact this
  have h4 := Measure.addHaar_preimage_linearMap (volume : Measure (ℝ × ℝ))
    (f := (planeMap s (b / s) 0 (t / s) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (by rw [h3]; exact ht0.ne') {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (1 : ℝ) ^ 2}
  rw [← h1, Measure.real]
  have h5 : (planeMap s (b / s) 0 (t / s) ⁻¹'
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (1 : ℝ) ^ 2}) =
      ((planeMap s (b / s) 0 (t / s) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ⁻¹'
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (1 : ℝ) ^ 2}) := rfl
  rw [h5, h4, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 ht0)]
  rw [Measure.real] at h2
  rw [h2]
  field_simp

/-! ## 4. Three promises kept -/

private lemma bell_radius : ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2) = 1 / 2 := by
  have hd : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun r => -exp (-r ^ 2) / 2) (r * exp (-r ^ 2)) r := by
    intro r _
    have := (((hasDerivAt_pow 2 r).neg).exp.neg).div_const 2
    refine this.congr_deriv ?_
    simp
    ring
  have hi : IntegrableOn (fun r : ℝ => r * exp (-r ^ 2)) (Ioi 0) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn
      (s := Ioi 0)
    simpa only [neg_mul, one_mul] using this
  have ht : Tendsto (fun r : ℝ => -exp (-r ^ 2) / 2) atTop (𝓝 (-0 / 2)) := by
    refine Tendsto.div_const (Tendsto.neg ?_) 2
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop two_ne_zero)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  norm_num

/-- **The Gaussian integral by polar coordinates.** The square of the integral
is a double integral, by Fubini's theorem; polar coordinates give
`2π ∫₀^∞ r e^{-r²} dr = π`. -/
theorem gauss_polar :
    (∫ x : ℝ, exp (-x ^ 2)) ^ 2 =
      ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) ∧
    ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) =
      2 * π * ∫ r in Ioi 0, r * exp (-r ^ 2) ∧
    ∫ r in Ioi 0, r * exp (-r ^ 2) = 1 / 2 ∧
    ∫ x : ℝ, exp (-x ^ 2) = √π := by
  have h1 : (∫ x : ℝ, exp (-x ^ 2)) ^ 2 =
      ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) := by
    rw [sq, Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← exp_add]
    congr 1
    ring
  have h2 : ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) =
      2 * π * ∫ r in Ioi 0, r * exp (-r ^ 2) := by
    rw [← polar_radial fun r => exp (-r ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [Real.sq_sqrt (by positivity)]
  refine ⟨h1, h2, bell_radius, ?_⟩
  rw [h2, bell_radius] at h1
  have h3 : 0 ≤ ∫ x : ℝ, exp (-x ^ 2) :=
    integral_nonneg fun x => (exp_pos _).le
  rw [← Real.sqrt_sq h3, h1]
  congr 1
  ring

/-- The sum `s = x + y` and the share `u = x/s` as new variables. -/
noncomputable def share (q : ℝ × ℝ) : ℝ × ℝ := (q.1 * q.2, q.1 * (1 - q.2))

/-- **Sum and share.** The map `x = su`, `y = s(1 - u)` sends the strip
`s > 0`, `0 < u < 1` one-to-one onto the quarter `x, y > 0`; its determinant
is `-s`. Hence `dx dy = s ds du`. -/
theorem sum_share (f : ℝ × ℝ → ℝ) :
    (∀ s u, HasFDerivAt share (planeMap u s (1 - u) (-s)) (s, u) ∧
      !![u, s; 1 - u, -s].det = -s) ∧
    InjOn share (Ioi 0 ×ˢ Ioo 0 1) ∧
    share '' (Ioi 0 ×ˢ Ioo 0 1) = Ioi 0 ×ˢ Ioi 0 ∧
    ∫ p in Ioi 0 ×ˢ Ioi 0, f p =
      ∫ q in Ioi 0 ×ˢ Ioo 0 1, q.1 * f (q.1 * q.2, q.1 * (1 - q.2)) := by
  have hd : ∀ s u, HasFDerivAt share (planeMap u s (1 - u) (-s)) (s, u) ∧
      !![u, s; 1 - u, -s].det = -s := by
    intro s u
    constructor
    · have hs : HasFDerivAt (fun q : ℝ × ℝ => q.1)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, u) := hasFDerivAt_fst
      have hu : HasFDerivAt (fun q : ℝ × ℝ => q.2)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, u) := hasFDerivAt_snd
      refine ((hs.mul hu).prodMk (hs.mul (hu.const_sub 1))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p => ?_
      simp only [planeMap]
      simp
      exact ⟨by ring, by ring⟩
    · rw [Matrix.det_fin_two_of]
      ring
  have hi : InjOn share (Ioi 0 ×ˢ Ioo 0 1) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩ ⟨s', u'⟩ ⟨hs', hu'⟩ h
    simp only [share, Prod.mk.injEq] at h
    have hs : 0 < s := hs
    have e1 : s = s' := by linear_combination h.1 + h.2
    subst e1
    rw [mul_left_cancel₀ hs.ne' h.1]
  have him : share '' (Ioi 0 ×ˢ Ioo 0 1) = Ioi 0 ×ˢ Ioi 0 := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, h⟩
      have hs : 0 < s := hs
      have hu : u ∈ Ioo (0 : ℝ) 1 := hu
      rw [← h]
      exact ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
    · rintro ⟨hx, hy⟩
      have hx : 0 < x := hx
      have hy : 0 < y := hy
      have hxy : 0 < x + y := add_pos hx hy
      refine ⟨(x + y, x / (x + y)), ⟨hxy, div_pos hx hxy, ?_⟩, ?_⟩
      · rw [div_lt_one hxy]
        linarith
      · simp only [share, Prod.mk.injEq]
        constructor <;> field_simp
        ring
  refine ⟨hd, hi, him, ?_⟩
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun q _ => (hd q.1 q.2).1.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hm fun q hq => ?_
  have hs : (0 : ℝ) < q.1 := hq.1
  have hd' := (hd q.1 q.2).2
  rw [Matrix.det_fin_two_of] at hd'
  simp only [planeMap_det, hd', smul_eq_mul, abs_neg, abs_of_pos hs]
  rfl

/-- **The proof of the formula for Beta.** `Γ(p) Γ(q)` is the double integral
of `x^{p-1} y^{q-1} e^{-x-y}` over the quarter; in the variables sum and share
it is `Γ(p + q) Β(p, q)`. -/
theorem gamma_product {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Gamma p * Gamma q = ∫ v in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      v.1 ^ (p - 1) * v.2 ^ (q - 1) * exp (-(v.1 + v.2)) ∧
    ∫ v in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      v.1 ^ (p - 1) * v.2 ^ (q - 1) * exp (-(v.1 + v.2)) =
      Gamma (p + q) * IntroGamma.Beta p q ∧
    IntroGamma.Beta p q = Gamma p * Gamma q / Gamma (p + q) := by
  have h1 : Gamma p * Gamma q = ∫ v in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      v.1 ^ (p - 1) * v.2 ^ (q - 1) * exp (-(v.1 + v.2)) := by
    rw [(IntroGamma.gamma_def hp).1, (IntroGamma.gamma_def hq).1,
      ← integral_prod_mul, Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [neg_add, exp_add]
    ring
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have h2 : ∫ v in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      v.1 ^ (p - 1) * v.2 ^ (q - 1) * exp (-(v.1 + v.2)) =
      Gamma (p + q) * IntroGamma.Beta p q := by
    rw [(sum_share _).2.2.2, (IntroGamma.gamma_def (add_pos hp hq)).1,
      IntroGamma.Beta, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_prod_mul,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine setIntegral_congr_fun hm fun v hv => ?_
    have hs : (0 : ℝ) < v.1 := hv.1
    have hu : v.2 ∈ Ioo (0 : ℝ) 1 := hv.2
    have h3 : (0 : ℝ) ≤ 1 - v.2 := by linarith [hu.2]
    simp only
    rw [mul_rpow hs.le hu.1.le, mul_rpow hs.le h3]
    have h4 : v.1 ^ (p + q - 1) = v.1 * v.1 ^ (p - 1) * v.1 ^ (q - 1) := by
      rw [← rpow_one_add' hs.le (by linarith), ← rpow_add hs]
      congr 1
      ring
    have h5 : v.1 * v.2 + v.1 * (1 - v.2) = v.1 := by ring
    rw [h4, h5]
    ring
  refine ⟨h1, h2, ?_⟩
  have h3 := Gamma_pos_of_pos (add_pos hp hq)
  rw [h1, h2]
  field_simp

/-- **Shells in dimension `n`.** For `n ≥ 1` the integral over `ℝⁿ` of a
function of the distance is the integral over the radii with the factor
`n ω_n r^{n-1}`, the derivative of the volume `ω_n rⁿ` of the ball. -/
theorem shells {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n), g ‖x‖ =
      ∫ r in Ioi 0, n * IntroGamma.ω n * r ^ (n - 1) * g r := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [integral_fun_norm_addHaar volume g, IntroGamma.ball_volume hn,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [smul_eq_mul]
  ring

/-! ## 5. Mass, centre, inertia -/

private lemma sph_norm (r θ φ : ℝ) : (sph (r, θ, φ)).1 ^ 2 +
    (sph (r, θ, φ)).2.1 ^ 2 + (sph (r, θ, φ)).2.2 ^ 2 = r ^ 2 := by
  simp only [sph]
  linear_combination r ^ 2 * sin θ ^ 2 * sin_sq_add_cos_sq φ +
    r ^ 2 * sin_sq_add_cos_sq θ

/-- An integrand that splits into factors in spherical coordinates. -/
private lemma sph_product {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (f : ℝ × ℝ × ℝ → ℝ) (a b : ℝ → ℝ)
    (h : ∀ r θ φ, 0 < r → θ ∈ Ioo 0 π → φ ∈ Ioo (-π) π →
      r ^ 2 * sin θ * S.indicator f (sph (r, θ, φ)) = a r * b θ) :
    ∫ p in S, f p =
      2 * π * ((∫ r in Ioi 0, a r) * ∫ θ in Ioo 0 π, b θ) := by
  have h2 : ∀ q ∈ sphBox, q.1 ^ 2 * sin q.2.1 * S.indicator f (sph q) =
      a q.1 * (b q.2.1 * 1) := by
    rintro ⟨r, θ, φ⟩ ⟨hr, hθ, hφ⟩
    rw [mul_one]
    exact h r θ φ hr hθ hφ
  rw [← integral_indicator hS, spherical_integral,
    setIntegral_congr_fun sphBox_measurable h2, sphBox_eq,
    integral_prod_mul a (fun q : ℝ × ℝ => b q.1 * 1),
    integral_prod_mul b (fun _ : ℝ => (1 : ℝ)),
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [smul_eq_mul]
  ring

private lemma cut_power {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∫ r in Ioi 0, (Iic R).indicator (fun r : ℝ => r ^ n) r =
      R ^ (n + 1) / (n + 1) := by
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hR, integral_pow]
  simp

/-- **The centre of mass** of the body `K` with the density `ρ`: the mean of
the points of the body, weighted by the density. -/
noncomputable def centre {n : ℕ} (K : Set (Fin n → ℝ))
    (ρ : (Fin n → ℝ) → ℝ) : Fin n → ℝ :=
  (∫ x in K, ρ x)⁻¹ • ∫ x in K, ρ x • x

/-- **Symmetry finds the centre.** Let `x ↦ Ax + b` with `|det A| = 1` (a
mirror, a rotation, any motion) keep the body and its density. Then it keeps
the centre of mass. So the centre lies on every mirror of the body. -/
theorem centre_motion {n : ℕ} {K : Set (Fin n → ℝ)} (hK : MeasurableSet K)
    {ρ : (Fin n → ℝ) → ℝ} (h1 : IntegrableOn ρ K)
    (h2 : IntegrableOn (fun x => ρ x • x) K) (hM : ∫ x in K, ρ x ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hA : |A.det| = 1)
    (hS : (fun x => A.mulVec x + b) '' K = K)
    (hρ : ∀ x ∈ K, ρ (A.mulVec x + b) = ρ x) :
    A.mulVec (centre K ρ) + b = centre K ρ := by
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap A.mulVecLin with hL
  have hLx : ∀ x, L x = A.mulVec x := fun x => rfl
  have hdet : L.det = A.det := by
    rw [hL, LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin]
  have hinj : InjOn (fun x => A.mulVec x + b) K := by
    intro x _ y _ h
    have h' : A.mulVec x = A.mulVec y := add_right_cancel h
    have hu : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      simp [h0] at hA
    exact Matrix.mulVec_injective_of_isUnit hu h'
  have h3 : ∫ y in K, ρ y • y = ∫ x in K, ρ x • (A.mulVec x + b) := by
    have hd : ∀ x ∈ K, HasFDerivWithinAt (fun x => A.mulVec x + b) L K x :=
      fun x _ => (L.hasFDerivAt.add_const b).hasFDerivWithinAt
    conv_lhs => rw [← hS]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK hd hinj]
    refine setIntegral_congr_fun hK fun x hx => ?_
    simp only [hdet, hA, one_smul, hρ x hx]
  have h4 : ∫ x in K, ρ x • (A.mulVec x + b) =
      L (∫ x in K, ρ x • x) + (∫ x in K, ρ x) • b := by
    rw [← ContinuousLinearMap.integral_comp_comm L h2,
      ← integral_smul_const, ← integral_add (L.integrable_comp h2)
        (h1.smul_const b)]
    refine setIntegral_congr_fun hK fun x _ => ?_
    simp only [smul_add, hLx, Matrix.mulVec_smul]
  rw [h4] at h3
  have h5 := congrArg (fun v => (∫ x in K, ρ x)⁻¹ • v) h3
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hM, one_smul] at h5
  rw [centre, ← hLx, map_smul]
  exact h5.symm

/-- **Worked example.** The centre of a homogeneous half-ball of radius `R`
lies on its axis at the height `3R/8`. -/
theorem half_ball_centre {R : ℝ} (hR : 0 < R) :
    volume.real {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      0 ≤ p.2.2} = 2 / 3 * π * R ^ 3 ∧
    ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      0 ≤ p.2.2}, p.2.2 = π * R ^ 4 / 4 ∧
    π * R ^ 4 / 4 / (2 / 3 * π * R ^ 3) = 3 * R / 8 := by
  have hs : {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) * cos (π / 2) ≤ p.2.2} =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
        0 ≤ p.2.2} := by
    simp only [cos_pi_div_two, mul_zero]
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ |
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧ 0 ≤ p.2.2} := by
    have h1 : IsClosed {p : ℝ × ℝ × ℝ |
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact (h1.inter h2).measurableSet
  have hpi := pi_pos
  refine ⟨?_, ?_, by field_simp; ring⟩
  · have h := sector_volume (α := π / 2) hR.le (by positivity) (by linarith)
    rw [hs, cos_pi_div_two] at h
    rw [h]
    ring
  · rw [sph_product hm (fun p => p.2.2)
      ((Iic R).indicator fun r => r ^ 3)
      ((Iic (π / 2)).indicator fun θ => sin θ * cos θ)]
    · rw [cut_power hR.le, setIntegral_indicator measurableSet_Iic]
      have h6 : Ioo 0 π ∩ Iic (π / 2) = Ioc 0 (π / 2) := by
        ext t
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, by linarith⟩, h3⟩
      rw [h6, ← intervalIntegral.integral_of_le (by positivity),
        integral_sin_mul_cos₁]
      norm_num
      ring
    · intro r θ φ hr hθ _
      have h4 : sph (r, θ, φ) ∈ {p : ℝ × ℝ × ℝ |
          p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧ 0 ≤ p.2.2} ↔
          r ≤ R ∧ θ ≤ π / 2 := by
        rw [mem_ofPred_eq, sph_norm]
        refine and_congr (sq_le_sq₀ hr.le hR.le) ?_
        simp only [sph]
        rw [mul_nonneg_iff_of_pos_left hr]
        constructor
        · intro h
          by_contra h'
          exact absurd (cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h')
            (by linarith [hθ.2])) (not_lt.2 h)
        · intro h
          exact cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], h⟩
      by_cases h5 : r ≤ R ∧ θ ≤ π / 2
      · rw [indicator_of_mem (h4.2 h5), indicator_of_mem (mem_Iic.2 h5.1),
          indicator_of_mem (mem_Iic.2 h5.2)]
        simp only [sph]
        ring
      · rw [indicator_of_notMem fun h => h5 (h4.1 h), mul_zero]
        by_cases h6 : r ≤ R
        · rw [indicator_of_notMem (s := Iic (π / 2)) fun h => h5 ⟨h6, h⟩,
            mul_zero]
        · rw [indicator_of_notMem (s := Iic R) h6, zero_mul]

/-- **The ball.** The integral of the squared distance from the axis `z` over
the ball of radius `R` is `8πR⁵/15`; so a homogeneous ball of mass `M` has the
moment of inertia `2MR²/5`. The sum of the three equal moments is twice the
integral of `‖p‖²`. -/
theorem ball_inertia {R : ℝ} (hR : 0 < R) (M : ℝ) :
    ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
      (p.1 ^ 2 + p.2.1 ^ 2) = 8 / 15 * π * R ^ 5 ∧
    M / (4 / 3 * π * R ^ 3) * (8 / 15 * π * R ^ 5) = 2 / 5 * M * R ^ 2 ∧
    3 * (8 / 15 * π * R ^ 5) =
      2 * ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
        √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ^ 2 := by
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ |
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hpi := pi_pos
  refine ⟨?_, by field_simp; ring, ?_⟩
  · rw [sph_product hm (fun p => p.1 ^ 2 + p.2.1 ^ 2)
      ((Iic R).indicator fun r => r ^ 4) (fun θ => sin θ ^ 3)]
    · rw [cut_power hR.le, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hpi.le, integral_sin_pow_three]
      norm_num
      ring
    · intro r θ φ hr hθ _
      have h4 : sph (r, θ, φ) ∈ {p : ℝ × ℝ × ℝ |
          p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} ↔ r ≤ R := by
        rw [mem_ofPred_eq, sph_norm]
        exact sq_le_sq₀ hr.le hR.le
      have h5 : (sph (r, θ, φ)).1 ^ 2 + (sph (r, θ, φ)).2.1 ^ 2 =
          r ^ 2 * sin θ ^ 2 := by
        simp only [sph]
        linear_combination r ^ 2 * sin θ ^ 2 * sin_sq_add_cos_sq φ
      simp only [indicator, h4, mem_Iic, h5]
      split_ifs <;> ring
  · rw [ball_integral (fun r => r ^ 2) hR.le]
    have h1 : ∀ r ∈ uIcc 0 R, r ^ 2 * r ^ 2 = r ^ 4 := fun r _ => by ring
    rw [intervalIntegral.integral_congr h1, integral_pow]
    norm_num
    ring

/-- **The disc** (and the full cylinder, which is a pile of discs): the
integral of the squared distance from the centre is `πR⁴/2`, so the moment
about the axis is `MR²/2`. -/
theorem disc_inertia {R : ℝ} (hR : 0 < R) (M : ℝ) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2},
      √(p.1 ^ 2 + p.2 ^ 2) ^ 2 = π * R ^ 4 / 2 ∧
    M / (π * R ^ 2) * (π * R ^ 4 / 2) = M * R ^ 2 / 2 := by
  have hpi := pi_pos
  refine ⟨?_, by field_simp⟩
  rw [disc_integral (fun r => r ^ 2) hR.le]
  have h1 : ∀ r ∈ uIcc 0 R, r * r ^ 2 = r ^ 3 := fun r _ => by ring
  rw [intervalIntegral.integral_congr h1, integral_pow]
  norm_num
  ring

/-- **The full cylinder** of the height `L` is a pile of discs, so its moment
about the axis is `MR²/2` too. -/
theorem cylinder_inertia {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (M : ℝ) :
    ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≤ R ^ 2 ∧ p.2.2 ∈ Icc 0 L},
      (p.1 ^ 2 + p.2.1 ^ 2) = π * R ^ 4 / 2 * L ∧
    M / (π * R ^ 2 * L) * (π * R ^ 4 / 2 * L) = M * R ^ 2 / 2 := by
  have hpi := pi_pos
  constructor
  · have h1 : MeasurePreserving
        (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) volume volume :=
      volume_preserving_prodAssoc.symm
    have h2 := h1.setIntegral_preimage_emb
      (MeasurableEquiv.prodAssoc.symm.measurableEmbedding)
      (fun q : (ℝ × ℝ) × ℝ => (q.1.1 ^ 2 + q.1.2 ^ 2) * 1)
      ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} ×ˢ Icc 0 L)
    have h5 : ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} ×ˢ Icc 0 L,
        (q.1.1 ^ 2 + q.1.2 ^ 2) * 1 =
        (∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2},
          (q.1 ^ 2 + q.2 ^ 2)) * ∫ _z in Icc 0 L, (1 : ℝ) :=
      setIntegral_prod_mul (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
        (fun _ : ℝ => (1 : ℝ)) _ _
    have h3 := (disc_inertia hR M).1
    have h4 : ∀ q : ℝ × ℝ, √(q.1 ^ 2 + q.2 ^ 2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
      fun q => Real.sq_sqrt (by positivity)
    simp only [h4] at h3
    rw [h5, h3] at h2
    simp only [mul_one, integral_const, smul_eq_mul,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Icc_of_le hL.le, sub_zero] at h2
    exact h2
  · field_simp

/-- **Parallel axes** (Huygens, Steiner), for every distribution `μ` of mass:
points, wires, plates, bodies. If the centre of mass lies on the axis `z`,
then the moment about the parallel axis through `(a, b)` is larger by
`M (a² + b²)`. -/
theorem parallel_axes {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ]
    (hx : Integrable (fun p : ℝ × ℝ × ℝ => p.1) μ)
    (hy : Integrable (fun p : ℝ × ℝ × ℝ => p.2.1) μ)
    (h2 : Integrable (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2) μ)
    (cx : ∫ p, p.1 ∂μ = 0) (cy : ∫ p, p.2.1 ∂μ = 0) (a b : ℝ) :
    ∫ p, ((p.1 - a) ^ 2 + (p.2.1 - b) ^ 2) ∂μ =
      (∫ p, (p.1 ^ 2 + p.2.1 ^ 2) ∂μ) + μ.real univ * (a ^ 2 + b ^ 2) := by
  have h : ∀ p : ℝ × ℝ × ℝ, (p.1 - a) ^ 2 + (p.2.1 - b) ^ 2 =
      (p.1 ^ 2 + p.2.1 ^ 2) + ((-2 * a) * p.1 + ((-2 * b) * p.2.1 +
        (a ^ 2 + b ^ 2))) := fun p => by ring
  have i3 : Integrable (fun p : ℝ × ℝ × ℝ =>
      (-2 * b) * p.2.1 + (a ^ 2 + b ^ 2)) μ :=
    (hy.const_mul _).add (integrable_const _)
  have i2 : Integrable (fun p : ℝ × ℝ × ℝ =>
      (-2 * a) * p.1 + ((-2 * b) * p.2.1 + (a ^ 2 + b ^ 2))) μ :=
    (hx.const_mul _).add i3
  simp only [h]
  rw [integral_add h2 i2, integral_add (hx.const_mul _) i3,
    integral_add (hy.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, cx, cy, integral_const,
    smul_eq_mul]
  ring

/-! ## 6. Newton's theorem -/

/-- The square of the distance between a point of the shell and a point at the
distance `r` from the centre is positive, except where the two meet. -/
private lemma dist_pos {r R θ : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : r ≠ R ∨ cos θ < 1) : 0 < R ^ 2 + r ^ 2 - 2 * R * r * cos θ := by
  have h1 : R ^ 2 + r ^ 2 - 2 * R * r * cos θ =
      (R - r) ^ 2 + 2 * (R * r) * (1 - cos θ) := by ring
  have h2 := cos_le_one θ
  have h3 := mul_pos hR hr
  rw [h1]
  rcases h with h | h
  · have : 0 < (R - r) ^ 2 := by
      have := sub_ne_zero.2 h.symm
      positivity
    nlinarith
  · nlinarith [sq_nonneg (R - r)]

private lemma cos_lt_one_of {θ : ℝ} (h : θ ∈ Ioo 0 π) : cos θ < 1 := by
  have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨h.1.le, h.2.le⟩ h.1
  rwa [cos_zero] at this

/-- **The substitution of Newton's theorem.** For the distance
`s = √(R² + r² - 2Rr cos θ)` the derivative in `θ` is `Rr sin θ/s`. -/
theorem shell_distance {r R θ : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : r ≠ R ∨ cos θ < 1) :
    HasDerivAt (fun θ => √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
      (R * r * sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ)) θ := by
  have h1 := (((hasDerivAt_cos θ).const_mul (2 * R * r)).const_sub
    (R ^ 2 + r ^ 2)).sqrt (dist_pos hr hR h).ne'
  refine h1.congr_deriv ?_
  ring

private lemma shell_integrable {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IntervalIntegrable (fun θ => sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
      volume 0 π := by
  have h1 : IntegrableOn
      (fun θ => R * r * sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
      (Ioc 0 π) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun θ => √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
      (Continuous.continuousOn (by fun_prop))
      (fun θ hθ => shell_distance hr hR (Or.inr (cos_lt_one_of hθ)))
      fun θ hθ => ?_
    have := (sin_pos_of_mem_Ioo hθ).le
    positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  have h2 : (fun θ => sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ)) =
      fun θ => (R * r)⁻¹ *
        (R * r * sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ)) := by
    funext θ
    have := mul_pos hR hr
    field_simp
  rw [h2]
  exact h1.const_mul _

/-- **The potential of a spherical shell.** For a point at the distance
`r > 0` from the centre of the shell of radius `R`, the integral of `sin θ/s`
over `0 < θ < π` is `2/max(r, R)`: the mean of `1/s` over the sphere is `1/r`
outside and `1/R` inside. -/
theorem shell_potential {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫ θ in 0..π, sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) =
      2 / max r R := by
  have hRr := mul_pos hR hr
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le
    (f := fun θ => √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) / (R * r))
    (f' := fun θ => sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
    (Continuous.continuousOn (by fun_prop)) (fun θ hθ => by
      refine ((shell_distance hr hR (Or.inr (cos_lt_one_of hθ))).div_const
        (R * r)).congr_deriv ?_
      field_simp) (shell_integrable hr hR)
  rw [h1]
  have e1 : R ^ 2 + r ^ 2 - 2 * R * r * cos π = (R + r) ^ 2 := by
    rw [cos_pi]; ring
  have e2 : R ^ 2 + r ^ 2 - 2 * R * r * cos 0 = (R - r) ^ 2 := by
    rw [cos_zero]; ring
  simp only [e1, e2]
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]
  rcases le_total r R with h | h
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    field_simp
    ring
  · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    field_simp
    ring

/-- **The force of a spherical shell**, computed directly: the component of
the attraction towards the centre. Outside, the integral is `2/r²`, as for a
point mass in the centre; inside it is `0`. -/
theorem shell_force {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (R < r → ∫ θ in 0..π, (r - R * cos θ) /
      √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) ^ 3 * sin θ = 2 / r ^ 2) ∧
    (r < R → ∫ θ in 0..π, (r - R * cos θ) /
      √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) ^ 3 * sin θ = 0) := by
  have key : r ≠ R → ∫ θ in 0..π, (r - R * cos θ) /
      √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) ^ 3 * sin θ =
      1 / r ^ 2 - (R - r) / (r ^ 2 * |R - r|) := by
    intro hne
    have hpos : ∀ θ, 0 < R ^ 2 + r ^ 2 - 2 * R * r * cos θ := fun θ =>
      dist_pos hr hR (Or.inl hne)
    have hs : ∀ θ, 0 < √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) := fun θ =>
      Real.sqrt_pos.2 (hpos θ)
    have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun θ => (R - r * cos θ) /
        (r ^ 2 * √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ)))
        ((r - R * cos θ) / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) ^ 3 *
          sin θ) θ := by
      intro θ _
      have h1 := ((hasDerivAt_cos θ).const_mul r).const_sub R
      have h2 :=
        (shell_distance (θ := θ) hr hR (Or.inl hne)).const_mul (r ^ 2)
      have h3 := h1.div h2 (mul_pos (pow_pos hr 2) (hs θ)).ne'
      refine h3.congr_deriv ?_
      have h4 := Real.sq_sqrt (hpos θ).le
      have h5 := (hs θ).ne'
      set s := √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) with hs'
      field_simp
      have h6 : s ^ 2 = R ^ 2 + r ^ 2 - 2 * R * r * cos θ := h4
      linear_combination sin θ * h6
    have hc : Continuous fun θ => (r - R * cos θ) /
        √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) ^ 3 * sin θ := by
      have h1 : ∀ θ, √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ) ^ 3 ≠ 0 := fun θ =>
        (pow_pos (hs θ) 3).ne'
      fun_prop (disch := exact h1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable _ _)]
    have e1 : R ^ 2 + r ^ 2 - 2 * R * r * cos π = (R + r) ^ 2 := by
      rw [cos_pi]; ring
    have e2 : R ^ 2 + r ^ 2 - 2 * R * r * cos 0 = (R - r) ^ 2 := by
      rw [cos_zero]; ring
    rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs, cos_pi,
      cos_zero]
    have h7 : 0 < R + r := by positivity
    field_simp
    ring
  constructor
  · intro h
    rw [key h.ne', abs_of_neg (sub_neg.2 h)]
    have h1 : R - r ≠ 0 := (sub_neg.2 h).ne
    field_simp
    norm_num
  · intro h
    rw [key h.ne, abs_of_pos (sub_pos.2 h)]
    have h1 : R - r ≠ 0 := (sub_pos.2 h).ne'
    field_simp
    norm_num

/-- The length of the vector `p` of the space. -/
noncomputable def len (p : ℝ × ℝ × ℝ) : ℝ :=
  √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

/-- The matrix of the mirror whose plane passes through `0` and is orthogonal
to the unit vector `(a, b, c)`. -/
private noncomputable def mirrorMatrix (a b c : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - 2 * a * a, -(2 * a * b), -(2 * a * c);
     -(2 * b * a), 1 - 2 * b * b, -(2 * b * c);
     -(2 * c * a), -(2 * c * b), 1 - 2 * c * c]

private lemma mirror_apply (a b c : ℝ) (p : ℝ × ℝ × ℝ) :
    spaceMap (mirrorMatrix a b c) p =
      (p.1 - 2 * (a * p.1 + b * p.2.1 + c * p.2.2) * a,
        p.2.1 - 2 * (a * p.1 + b * p.2.1 + c * p.2.2) * b,
        p.2.2 - 2 * (a * p.1 + b * p.2.1 + c * p.2.2) * c) := by
  simp [spaceMap, mirrorMatrix]
  exact ⟨by ring, by ring, by ring⟩

private lemma mirror_twice {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (p : ℝ × ℝ × ℝ) : spaceMap (mirrorMatrix a b c)
      (spaceMap (mirrorMatrix a b c) p) = p := by
  obtain ⟨x, y, z⟩ := p
  rw [mirror_apply, mirror_apply]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 4 * (a * x + b * y + c * z) * a * h
  · linear_combination 4 * (a * x + b * y + c * z) * b * h
  · linear_combination 4 * (a * x + b * y + c * z) * c * h

private lemma mirror_len {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (p : ℝ × ℝ × ℝ) : len (spaceMap (mirrorMatrix a b c) p) = len p := by
  obtain ⟨x, y, z⟩ := p
  rw [mirror_apply, len, len]
  congr 1
  linear_combination 4 * (a * x + b * y + c * z) ^ 2 * h

/-- A mirror keeps every integral over the space. -/
private lemma mirror_integral {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ p, f (spaceMap (mirrorMatrix a b c) p) = ∫ p, f p := by
  set T := spaceMap (mirrorMatrix a b c) with hT
  have hdet : T.det = -1 := by
    rw [hT, spaceMap_det, mirrorMatrix, Matrix.det_fin_three]
    simp
    linear_combination -2 * h
  have hinj : InjOn T univ := fun x _ y _ hxy => by
    rw [← mirror_twice h x, ← mirror_twice h y, ← hT, hxy]
  have hsurj : T '' univ = univ := by
    rw [image_univ, range_eq_univ]
    exact fun y => ⟨T y, mirror_twice h y⟩
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ => T.hasFDerivAt.hasFDerivWithinAt) hinj f
  rw [hsurj, setIntegral_univ, setIntegral_univ] at h1
  rw [h1]
  simp [hdet]

/-- A mirror carries every point `x ≠ 0` to the axis `z`. -/
private lemma mirror_to_axis {x : ℝ × ℝ × ℝ} (hx : 0 < len x)
    (hne : x ≠ (0, 0, len x)) : ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      spaceMap (mirrorMatrix a b c) x = (0, 0, len x) := by
  obtain ⟨u, v, w⟩ := x
  set r := len (u, v, w) with hr
  have h1 : r ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
    rw [hr, len, Real.sq_sqrt (by positivity)]
  have h2 : 0 < u ^ 2 + v ^ 2 + (w - r) ^ 2 := by
    by_contra h
    have h3 : u ^ 2 + v ^ 2 + (w - r) ^ 2 = 0 :=
      le_antisymm (not_lt.1 h) (by positivity)
    have hu : u = 0 := by
      nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (w - r)]
    have hv : v = 0 := by
      nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (w - r)]
    have hw : w - r = 0 := by
      nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (w - r)]
    exact hne (by rw [hu, hv, sub_eq_zero.1 hw])
  set N := √(u ^ 2 + v ^ 2 + (w - r) ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 h2
  have hN2 : N ^ 2 = u ^ 2 + v ^ 2 + (w - r) ^ 2 := Real.sq_sqrt h2.le
  refine ⟨u / N, v / N, (w - r) / N, ?_, ?_⟩
  · field_simp
    linarith
  · rw [mirror_apply]
    have h3 : 2 * (u / N * u + v / N * v + (w - r) / N * w) = N := by
      field_simp
      linear_combination -hN2 - h1
    simp only [h3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The angular part of the integral: the mean of `1/s` over the shell. -/
private lemma shell_mean {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Integrable (fun y : ℝ × ℝ =>
        sin y.1 / √(R ^ 2 + r ^ 2 - 2 * R * r * cos y.1))
      ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo (-π) π))) ∧
    ∫ y : ℝ × ℝ, sin y.1 / √(R ^ 2 + r ^ 2 - 2 * R * r * cos y.1)
      ∂((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo (-π) π))) =
      4 * π / max r R := by
  have h1 : Integrable
      (fun θ => sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
      (volume.restrict (Ioo 0 π)) := by
    have := shell_integrable hr hR
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le] at this
  have h2 : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioo (-π) π)) :=
    integrable_const _
  have h3 := h1.mul_prod h2
  simp only [mul_one] at h3
  refine ⟨h3, ?_⟩
  have h4 := integral_prod_mul (μ := volume.restrict (Ioo 0 π))
    (ν := volume.restrict (Ioo (-π) π))
    (fun θ => sin θ / √(R ^ 2 + r ^ 2 - 2 * R * r * cos θ))
    (fun _ : ℝ => (1 : ℝ))
  simp only [mul_one] at h4
  have h5 := shell_potential hr hR
  rw [intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo] at h5
  rw [h4, h5, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [pi_pos]), smul_eq_mul]
  ring

private lemma newton_axis {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    ∫ y, ρ (len y) / len ((0, 0, r) - y) =
      4 * π * ∫ s in Ioi 0, s ^ 2 * ρ s / max r s := by
  rw [spherical_integral]
  have h1 : ∀ q ∈ sphBox, q.1 ^ 2 * sin q.2.1 *
      (ρ (len (sph q)) / len ((0, 0, r) - sph q)) =
      (q.1 ^ 2 * ρ q.1) *
        (sin q.2.1 / √(q.1 ^ 2 + r ^ 2 - 2 * q.1 * r * cos q.2.1)) := by
    rintro ⟨s, θ, φ⟩ ⟨hs, -, -⟩
    have hs : 0 < s := hs
    have e1 : len (sph (s, θ, φ)) = s := by
      rw [len, sph_norm, Real.sqrt_sq hs.le]
    have e2 : len ((0, 0, r) - sph (s, θ, φ)) =
        √(s ^ 2 + r ^ 2 - 2 * s * r * cos θ) := by
      rw [len]
      congr 1
      simp only [sph, Prod.fst_sub, Prod.snd_sub]
      linear_combination s ^ 2 * sin θ ^ 2 * sin_sq_add_cos_sq φ +
        s ^ 2 * sin_sq_add_cos_sq θ
    rw [e1, e2]
    ring
  rw [setIntegral_congr_fun sphBox_measurable h1, sphBox_eq]
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * ρ q.1) *
      (sin q.2.1 / √(q.1 ^ 2 + r ^ 2 - 2 * q.1 * r * cos q.2.1)))
      ((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo (-π) π)))) :=
    (hρ.aestronglyMeasurable.comp_fst).mul
      (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ =>
        sin q.2.1 / √(q.1 ^ 2 + r ^ 2 - 2 * q.1 * r * cos q.2.1)
        ).aestronglyMeasurable
  have hi : Integrable (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * ρ q.1) *
      (sin q.2.1 / √(q.1 ^ 2 + r ^ 2 - 2 * q.1 * r * cos q.2.1)))
      ((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioo 0 π)).prod
          (volume.restrict (Ioo (-π) π)))) := by
    rw [integrable_prod_iff hm]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun s hs => ?_)
      exact (shell_mean hr hs).1.const_mul (s ^ 2 * ρ s)
    · have h2 : ∀ s ∈ Ioi (0 : ℝ), ∫ y : ℝ × ℝ, ‖(s ^ 2 * ρ s) *
          (sin y.1 / √(s ^ 2 + r ^ 2 - 2 * s * r * cos y.1))‖
          ∂((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioo (-π) π))) =
          |s ^ 2 * ρ s| * (4 * π / max r s) := by
        intro s hs
        rw [← (shell_mean hr hs).2, ← integral_const_mul]
        refine integral_congr_ae ?_
        rw [Measure.prod_restrict]
        refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
          (ae_of_all _ fun y hy => ?_)
        have h3 := (sin_pos_of_mem_Ioo hy.1).le
        simp only
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg h3 (Real.sqrt_nonneg _))]
      have h4 : IntegrableOn (fun s => |s ^ 2 * ρ s| * (4 * π / max r s))
          (Ioi 0) := by
        refine Integrable.mono' (g := fun s => 4 * π / r * |s ^ 2 * ρ s|)
          (hρ.abs.const_mul _) (hρ.abs.aestronglyMeasurable.mul
            (by fun_prop : Measurable fun s : ℝ => 4 * π / max r s
              ).aestronglyMeasurable) ?_
        refine ae_of_all _ fun s => ?_
        have h5 : 0 < max r s := lt_max_of_lt_left hr
        have h6 := pi_pos
        rw [Real.norm_eq_abs, abs_mul, abs_abs, mul_comm,
          abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact div_le_div_of_nonneg_left (by positivity) hr (le_max_left _ _)
      exact h4.congr_fun (fun s hs => (h2 s hs).symm) measurableSet_Ioi
  rw [integral_prod _ hi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only
  rw [integral_const_mul, (shell_mean hr hs).2]
  ring

/-- **Newton's theorem.** Let the density `ρ` depend on the distance `s` from
the centre only, and let the total mass `4π ∫ s² ρ(s) ds` be finite. At a
point `x ≠ 0` every shell of radius `s` acts as if its mass were in the
centre when `s ≤ ‖x‖`, and it adds the constant `1/s` per unit of mass when
`s ≥ ‖x‖`. -/
theorem newton_theorem {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {x : ℝ × ℝ × ℝ}
    (hx : 0 < len x) :
    ∫ y, ρ (len y) / len (x - y) =
      4 * π * ∫ s in Ioi 0, s ^ 2 * ρ s / max (len x) s := by
  rw [← newton_axis hρ hx]
  by_cases hne : x = (0, 0, len x)
  · conv_lhs => rw [hne]
  · obtain ⟨a, b, c, h, hT⟩ := mirror_to_axis hx hne
    rw [← mirror_integral h fun y => ρ (len y) / len ((0, 0, len x) - y)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [mirror_len h, ← hT, ← map_sub, mirror_len h]

/-- **The two cases.** If no mass lies farther from the centre than `x`, the
body acts at `x` as if its whole mass were in the centre. If no mass lies
nearer to the centre than `x`, the potential at `x` does not depend on `x`:
inside a hollow there is no force. -/
theorem newton_cases {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {x : ℝ × ℝ × ℝ}
    (hx : 0 < len x) :
    ((∀ s, len x < s → ρ s = 0) →
      ∫ y, ρ (len y) / len (x - y) = (∫ y, ρ (len y)) / len x) ∧
    ((∀ s, 0 < s → s < len x → ρ s = 0) →
      ∫ y, ρ (len y) / len (x - y) = 4 * π * ∫ s in Ioi 0, s * ρ s) := by
  constructor
  · intro h
    have h1 : ∫ y, ρ (len y) = 4 * π * ∫ s in Ioi 0, s ^ 2 * ρ s :=
      radial_integral ρ
    rw [newton_theorem hρ hx, h1, mul_div_assoc, ← integral_div]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rcases le_or_gt s (len x) with h2 | h2
    · rw [max_eq_left h2]
    · rw [h s h2]
      simp
  · intro h
    rw [newton_theorem hρ hx]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    rcases lt_or_ge s (len x) with h2 | h2
    · rw [h s hs h2]
      simp
    · rw [max_eq_right h2]
      field_simp

/-- In the centre itself every point of a shell of radius `s` has the
distance `s`. -/
theorem newton_centre (ρ : ℝ → ℝ) :
    ∫ y, ρ (len y) / len (0 - y) = 4 * π * ∫ s in Ioi 0, s * ρ s := by
  have h1 : ∀ y : ℝ × ℝ × ℝ, len (0 - y) = len y := by
    intro y
    simp [len]
  simp only [h1]
  have h2 : ∫ y, ρ (len y) / len y =
      4 * π * ∫ s in Ioi 0, s ^ 2 * (ρ s / s) :=
    radial_integral fun s => ρ s / s
  rw [h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s from hs).ne'
  field_simp

private lemma newton_integrable {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s => s ^ 2 * ρ s / max r s) (Ioi 0) := by
  refine Integrable.mono' (g := fun s => 1 / r * |s ^ 2 * ρ s|)
    (hρ.abs.const_mul _) (hρ.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun s : ℝ => (max r s)⁻¹
        ).aestronglyMeasurable) ?_
  refine ae_of_all _ fun s => ?_
  have h5 : 0 < max r s := lt_max_of_lt_left hr
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h5, div_eq_mul_one_div, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact one_div_le_one_div_of_le hr (le_max_left _ _)

/-- **The mass below and the shells above.** At the distance `r` from the
centre the potential is the mass below, divided by `r`, and the constants of
the shells above. -/
theorem newton_split {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi 0, s ^ 2 * ρ s / max r s =
      (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r + ∫ s in Ioi r, s * ρ s := by
  have h1 := newton_integrable hρ hr
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (h1.mono_set Ioc_subset_Ioi_self) (h1.mono_set (Ioi_subset_Ioi hr.le))]
  congr 1
  · rw [intervalIntegral.integral_of_le hr.le, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [max_eq_left hs.2]
  · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have h2 : r < s := hs
    have h3 : 0 < s := hr.trans h2
    rw [max_eq_right h2.le]
    field_simp

/-- **The same for a cloud of charge.** The part of the cloud that is not
farther from the centre than `x` acts from the centre, and the rest adds a
constant. For a density without negative values the sum is at most the whole
charge, divided by the distance: this is how electrons screen a nucleus. -/
theorem newton_regions {ρ : ℝ → ℝ}
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {x : ℝ × ℝ × ℝ}
    (hx : 0 < len x) :
    ∫ y, ρ (len y) / len (x - y) =
      (∫ y in {y | len y ≤ len x}, ρ (len y)) / len x +
        ∫ y in {y | len x < len y}, ρ (len y) / len y ∧
    ((∀ s, 0 ≤ ρ s) →
      ∫ y, ρ (len y) / len (x - y) ≤ (∫ y, ρ (len y)) / len x) := by
  have hl : Measurable len := by
    unfold len
    fun_prop
  have h1 : ∫ y in {y | len y ≤ len x}, ρ (len y) =
      4 * π * ∫ s in (0 : ℝ)..len x, s ^ 2 * ρ s := by
    have h2 : ∫ y, (Iic (len x)).indicator ρ (len y) =
        4 * π * ∫ s in Ioi 0, s ^ 2 * (Iic (len x)).indicator ρ s :=
      radial_integral _
    have h3 : ∀ s, s ^ 2 * (Iic (len x)).indicator ρ s =
        (Iic (len x)).indicator (fun s => s ^ 2 * ρ s) s := by
      intro s
      simp only [indicator]
      split_ifs <;> simp
    simp only [h3] at h2
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hx.le] at h2
    have m1 : MeasurableSet {y : ℝ × ℝ × ℝ | len y ≤ len x} :=
      hl measurableSet_Iic
    rw [← h2, ← integral_indicator m1]
    rfl
  have h4 : ∫ y in {y | len x < len y}, ρ (len y) / len y =
      4 * π * ∫ s in Ioi (len x), s * ρ s := by
    have h2 : ∫ y, (Ioi (len x)).indicator (fun s => ρ s / s) (len y) =
        4 * π * ∫ s in Ioi 0, s ^ 2 *
          (Ioi (len x)).indicator (fun s => ρ s / s) s :=
      radial_integral _
    have h3 : ∀ s, s ^ 2 * (Ioi (len x)).indicator (fun s => ρ s / s) s =
        (Ioi (len x)).indicator (fun s => s * ρ s) s := by
      intro s
      simp only [indicator]
      split_ifs with h
      · have : s ≠ 0 := (hx.trans h).ne'
        field_simp
      · simp
    simp only [h3] at h2
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      sup_eq_right.2 hx.le] at h2
    have m2 : MeasurableSet {y : ℝ × ℝ × ℝ | len x < len y} :=
      hl measurableSet_Ioi
    rw [← h2, ← integral_indicator m2]
    rfl
  constructor
  · rw [newton_theorem hρ hx, newton_split hρ hx, h1, h4]
    ring
  · intro h0
    have h5 : ∫ y, ρ (len y) = 4 * π * ∫ s in Ioi 0, s ^ 2 * ρ s :=
      radial_integral ρ
    rw [newton_theorem hρ hx, h5, mul_div_assoc, ← integral_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_on (newton_integrable hρ hx) (hρ.div_const _)
      measurableSet_Ioi fun s _ => ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg s) (h0 s)) hx
      (le_max_left _ _)

/-- **Only the mass below pulls.** Let the density be continuous and the mass
finite. Along every ray from the centre, in the direction of the unit vector
`e`, the derivative of the potential at the distance `r` is `G/r²` times the
mass within the distance `r` from the centre. -/
theorem gravity_below (G : ℝ) {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hρ : IntegrableOn (fun s => s ^ 2 * ρ s) (Ioi 0)) {e : ℝ × ℝ × ℝ}
    (he : len e = 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => -(G * ∫ y, ρ (len y) / len (r • e - y)))
      (G * (4 * π * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r ^ 2) r := by
  have c1 : Continuous fun s => s ^ 2 * ρ s := by fun_prop
  have c2 : Continuous fun s => s * ρ s := by fun_prop
  have h1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s)
      (r ^ 2 * ρ r) r :=
    intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _)
      (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt
  have h2 : HasDerivAt (fun u => ∫ s in u..(r + 1), s * ρ s) (-(r * ρ r)) r :=
    intervalIntegral.integral_hasDerivAt_left (c2.intervalIntegrable _ _)
      (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt
  have i2 : ∀ u, 0 < u → IntegrableOn (fun s => s * ρ s) (Ioi u) := by
    intro u hu
    refine ((newton_integrable hρ hu).mono_set
      (Ioi_subset_Ioi hu.le)).congr_fun (fun s hs => ?_) measurableSet_Ioi
    have h3 : u < s := hs
    have h4 : 0 < s := hu.trans h3
    simp only
    rw [max_eq_right h3.le]
    field_simp
  have hl : ∀ u : ℝ, 0 < u → len (u • e) = u := by
    intro u hu
    have h3 : len (u • e) = u * len e := by
      rw [len, len, ← Real.sqrt_sq hu.le, ← Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hu.le]
      congr 1
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h3, he, mul_one]
  have h3 := ((((h1.div (hasDerivAt_id r) hr.ne').add
    (h2.add_const (∫ s in Ioi (r + 1), s * ρ s))).const_mul
      (4 * π)).const_mul G).neg
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id_eq]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hr] with u hu
    rw [newton_theorem hρ (by rwa [hl u hu]), hl u hu, newton_split hρ hu,
      ← intervalIntegral.integral_interval_add_Ioi (i2 u hu)
        (i2 (r + 1) (by linarith))]
    rfl

/-- **The homogeneous ball** of mass `M` and radius `R`: the sum of `dm/s`
over the ball is `M/r` at the distance `r ≥ R` from the centre, and
`M (3R² - r²)/(2R³)` at the distance `r ≤ R`. -/
theorem ball_potential {R : ℝ} (hR : 0 < R) (M : ℝ) {x : ℝ × ℝ × ℝ}
    (hx : 0 < len x) :
    (R ≤ len x → M / (4 / 3 * π * R ^ 3) *
      ∫ y in {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ R ^ 2},
        1 / len (x - y) = M / len x) ∧
    (len x ≤ R → M / (4 / 3 * π * R ^ 3) *
      ∫ y in {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ R ^ 2},
        1 / len (x - y) = M * (3 * R ^ 2 - len x ^ 2) / (2 * R ^ 3)) := by
  have hpi := pi_pos
  set r := len x with hr
  have hm : MeasurableSet
      {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ R ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h1 : ∀ s, s ^ 2 * (Iic R).indicator (fun _ => (1 : ℝ)) s =
      (Iic R).indicator (fun s => s ^ 2) s := by
    intro s
    simp only [indicator]
    split_ifs <;> simp
  have hρ : IntegrableOn
      (fun s => s ^ 2 * (Iic R).indicator (fun _ => (1 : ℝ)) s) (Ioi 0) := by
    simp only [h1]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic,
      IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set
      Ioc_subset_Icc_self
  have h2 := newton_theorem hρ hx
  have h3 : ∫ y, (Iic R).indicator (fun _ => (1 : ℝ)) (len y) / len (x - y) =
      ∫ y in {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ R ^ 2},
        1 / len (x - y) := by
    rw [← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [indicator, mem_Iic, mem_ofPred_eq, len,
      Real.sqrt_le_left hR.le]
    split_ifs <;> simp
  have h4 : ∫ s in Ioi 0, s ^ 2 * (Iic R).indicator (fun _ => (1 : ℝ)) s /
      max r s = ∫ s in (0 : ℝ)..R, s ^ 2 / max r s := by
    rw [intervalIntegral.integral_of_le hR.le, ← Ioi_inter_Iic,
      ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [indicator]
    split_ifs <;> simp
  rw [h3, ← hr, h4] at h2
  rw [h2]
  constructor
  · intro h
    have h5 : ∀ s ∈ uIcc 0 R, s ^ 2 / max r s = r⁻¹ * s ^ 2 := by
      intro s hs
      rw [uIcc_of_le hR.le] at hs
      rw [max_eq_left (hs.2.trans h)]
      ring
    rw [intervalIntegral.integral_congr h5,
      intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    norm_num
    ring
  · intro h
    have hc : Continuous fun s : ℝ => s ^ 2 / max r s := by
      have : ∀ s, max r s ≠ 0 := fun s => (lt_max_of_lt_left hx).ne'
      fun_prop (disch := exact this)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := r)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h5 : ∀ s ∈ uIcc 0 r, s ^ 2 / max r s = r⁻¹ * s ^ 2 := by
      intro s hs
      rw [uIcc_of_le hx.le] at hs
      rw [max_eq_left hs.2]
      ring
    have h6 : ∀ s ∈ uIcc r R, s ^ 2 / max r s = s := by
      intro s hs
      rw [uIcc_of_le h] at hs
      have : 0 < s := hx.trans_le hs.1
      rw [max_eq_right hs.1]
      field_simp
    rw [intervalIntegral.integral_congr h5,
      intervalIntegral.integral_congr h6,
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    field_simp
    ring

/-- **The strength of gravity** is the derivative of the potential: `GM/r²`
outside a homogeneous ball and `GM r/R³` inside, proportional to the distance
from the centre. At the surface the two agree. -/
theorem ball_gravity (G M : ℝ) {R : ℝ} (hR : 0 < R) :
    (∀ r, r ≠ 0 → HasDerivAt (fun r => -(G * M / r)) (G * M / r ^ 2) r) ∧
    (∀ r, HasDerivAt
      (fun r => -(G * (M * (3 * R ^ 2 - r ^ 2) / (2 * R ^ 3))))
      (G * M * r / R ^ 3) r) ∧
    G * M * R / R ^ 3 = G * M / R ^ 2 := by
  refine ⟨fun r hr => ?_, fun r => ?_, by field_simp⟩
  · have h := ((hasDerivAt_inv hr).const_mul (G * M)).neg
    simp only [div_eq_mul_inv]
    refine h.congr_deriv ?_
    ring
  · have h := (((((hasDerivAt_pow 2 r).const_sub (3 * R ^ 2)).const_mul
      M).div_const (2 * R ^ 3)).const_mul G).neg
    refine h.congr_deriv ?_
    simp
    field_simp

/-- **The tunnel.** With `ω² = GM/R³` the fall `r(t) = R cos ωt` through a
straight tunnel along a diameter satisfies `r'' = -(GM/R³) r`; it starts at
rest at one end and is at the other end after the time `π/ω`. A satellite on a
circular orbit of radius `R`, with `v²/R = GM/R²`, goes round once in the time
`2π/ω`. -/
theorem tunnel_motion {G M R ω : ℝ} (hR : 0 < R) (hω : 0 < ω)
    (h : ω ^ 2 = G * M / R ^ 3) :
    (∀ t, HasDerivAt (fun t => R * cos (ω * t)) (-(R * ω * sin (ω * t))) t) ∧
    (∀ t, HasDerivAt (fun t => -(R * ω * sin (ω * t)))
      (-(G * M / R ^ 3) * (R * cos (ω * t))) t) ∧
    R * cos (ω * 0) = R ∧ -(R * ω * sin (ω * 0)) = 0 ∧
    R * cos (ω * (π / ω)) = -R ∧
    ∀ v, 0 < v → v ^ 2 / R = G * M / R ^ 2 → 2 * π * R / v = 2 * π / ω := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => ω * t) ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨fun t => ?_, fun t => ?_, by simp, by simp, ?_, fun v hv hvR => ?_⟩
  · refine (((h1 t).cos).const_mul R).congr_deriv ?_
    ring
  · refine ((((h1 t).sin).const_mul (R * ω)).neg).congr_deriv ?_
    rw [← h]
    ring
  · rw [mul_div_cancel₀ _ hω.ne', cos_pi]
    ring
  · have h2 : v = ω * R := by
      have h3 : v ^ 2 = (ω * R) ^ 2 := by
        rw [mul_pow, h]
        field_simp at hvR ⊢
        linear_combination hvR
      exact (sq_eq_sq₀ hv.le (by positivity)).1 h3
    rw [h2]
    field_simp

/-- **Worked example.** With `GM = 3.986004 · 10¹⁴ m³/s²` and
`R = 6.371 · 10⁶ m` the fall through the tunnel takes `2530.4 s`, about `42`
minutes. -/
theorem tunnel_time :
    2530.3 < π / √(3.986004e14 / (6.371e6 : ℝ) ^ 3) ∧
    π / √(3.986004e14 / (6.371e6 : ℝ) ^ 3) < 2530.5 := by
  have h1 : (0.00124152 : ℝ) < √(3.986004e14 / (6.371e6 : ℝ) ^ 3) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have h2 : √(3.986004e14 / (6.371e6 : ℝ) ^ 3) < (0.00124156 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 := Real.pi_gt_d6
  have h4 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- **The race down a slope.** A body with the moment of inertia `k M R²` that
rolls down from the height `h` without sliding has the speed
`√(2gh/(1 + k))`, by the conservation of energy; its mass and its radius do
not matter. -/
theorem rolling_speed {M R g h k v : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hk : 0 ≤ k) (hv : 0 ≤ v)
    (E : M * g * h = M * v ^ 2 / 2 + k * M * R ^ 2 * (v / R) ^ 2 / 2) :
    v = √(2 * g * h / (1 + k)) := by
  have h1 : 2 * g * h / (1 + k) = v ^ 2 := by
    have h2 : 0 < 1 + k := by linarith
    rw [div_eq_iff h2.ne']
    have h3 : M * (2 * g * h) = M * (v ^ 2 * (1 + k)) := by
      have h4 : k * M * R ^ 2 * (v / R) ^ 2 = k * M * v ^ 2 := by
        field_simp
      rw [h4] at E
      linear_combination 2 * E
    exact mul_left_cancel₀ hM.ne' h3
  rw [h1, Real.sqrt_sq hv]

/-- **Worked example**, for `h = 1 m` and `g = 9.81 m/s²`, in metres per
second: sliding without friction `4.43`, a ball `3.74`, a full cylinder
`3.62`, a thin ring `3.13`. -/
theorem rolling_race :
    |√(2 * 9.81 * 1 / (1 + 0)) - 4.43| < 0.005 ∧
    |√(2 * 9.81 * 1 / (1 + 2 / 5)) - 3.74| < 0.005 ∧
    |√(2 * 9.81 * 1 / (1 + 1 / 2)) - 3.62| < 0.005 ∧
    |√(2 * 9.81 * 1 / (1 + 1)) - 3.13| < 0.005 := by
  have key : ∀ a x : ℝ, 0 < x - 0.005 → (x - 0.005) ^ 2 < a →
      a < (x + 0.005) ^ 2 → |√a - x| < 0.005 := by
    intro a x h0 h1 h2
    have h3 := Real.lt_sqrt_of_sq_lt h1
    have h4 : √a < x + 0.005 := (Real.sqrt_lt' (by linarith)).2 h2
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨key _ _ ?_ ?_ ?_, key _ _ ?_ ?_ ?_, key _ _ ?_ ?_ ?_,
    key _ _ ?_ ?_ ?_⟩ <;> norm_num

/-! ## 7. The exercises -/

/-- Exercise 1. The region `0 ≤ y ≤ 1`, `√y ≤ x ≤ 1` is also `0 ≤ x ≤ 1`,
`0 ≤ y ≤ x²`. In the new order the inner integral brings the factor `x²`. -/
theorem ex_order :
    (∫ y in (0 : ℝ)..1, ∫ x in (√y)..1, √(1 + x ^ 3)) =
      ∫ x in (0 : ℝ)..1, x ^ 2 * √(1 + x ^ 3) ∧
    ∫ x in (0 : ℝ)..1, x ^ 2 * √(1 + x ^ 3) = 2 / 9 * (2 * √2 - 1) ∧
    |2 / 9 * (2 * √2 - 1) - 0.4063| < 0.00005 := by
  have h1 := fubini_region (f := fun p => √(1 + p.1 ^ 3)) (g := fun _ => 0)
    (h := fun x => x ^ 2) (a := 0) (b := 1) zero_le_one (by fun_prop)
    (by fun_prop) (fun x _ => sq_nonneg x)
    (Continuous.continuousOn (by fun_prop))
  have h2 := fubini_region_swap (f := fun p => √(1 + p.1 ^ 3))
    (g := fun y => √y) (h := fun _ => 1) (c := 0) (d := 1) zero_le_one
    (Continuous.continuousOn (by fun_prop)) (by fun_prop)
    (fun y hy => Real.sqrt_le_one.2 hy.2)
    (Continuous.continuousOn (by fun_prop))
  have h3 : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (p.1 ^ 2)} =
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ Icc (√p.2) 1} := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h3, h4.trans (by nlinarith)⟩, (Real.sqrt_le_left h1).2 h4, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 : 0 ≤ p.1 := (Real.sqrt_nonneg _).trans h3
      exact ⟨⟨h5, h4⟩, h1, (Real.sqrt_le_left h5).1 h3⟩
  have h4 : ∀ x : ℝ, ∫ _y in (0 : ℝ)..x ^ 2, √(1 + x ^ 3) =
      x ^ 2 * √(1 + x ^ 3) := by
    intro x
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← h2, ← h3, h1]
    simp only [h4]
  · have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun x => 2 / 9 * ((1 + x ^ 3) * √(1 + x ^ 3)))
        (x ^ 2 * √(1 + x ^ 3)) x := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have h5 : 0 < 1 + x ^ 3 := by
        have := pow_nonneg hx.1 3
        linarith
      have h6 : HasDerivAt (fun x : ℝ => 1 + x ^ 3) (3 * x ^ 2) x := by
        simpa using (hasDerivAt_pow 3 x).const_add 1
      have h7 := (h6.mul (h6.sqrt h5.ne')).const_mul (2 / 9)
      refine h7.congr_deriv ?_
      have h8 : √(1 + x ^ 3) ≠ 0 := (Real.sqrt_pos.2 h5).ne'
      have h9 : √(1 + x ^ 3) ^ 2 = 1 + x ^ 3 := Real.sq_sqrt h5.le
      field_simp
      rw [h9]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
    ring
  · have h5 : (1.41421 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h6 : √2 < (1.41422 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith

/-- Exercise 2. The ellipse `2x² + 2xy + 2y² ≤ 3` has the area `π√3`; its
semi-axes are `1` and `√3`. -/
theorem ex_ellipse :
    volume.real {p : ℝ × ℝ |
      2 * p.1 ^ 2 + 2 * p.1 * p.2 + 2 * p.2 ^ 2 ≤ 3} = π * √3 := by
  have h := ellipse_area (a := 2 / 3) (b := 1 / 3) (c := 2 / 3) (by norm_num)
    (by norm_num)
  have h1 : {p : ℝ × ℝ | 2 * p.1 ^ 2 + 2 * p.1 * p.2 + 2 * p.2 ^ 2 ≤ 3} =
      {p : ℝ × ℝ | 2 / 3 * p.1 ^ 2 + 2 * (1 / 3) * p.1 * p.2 +
        2 / 3 * p.2 ^ 2 ≤ 1} := by
    ext p
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h2 : (2 / 3 * (2 / 3) - (1 / 3) ^ 2 : ℝ) = 3⁻¹ := by norm_num
  rw [h1, h, h2, Real.sqrt_inv, div_inv_eq_mul]

/-- Exercise 3. A ball of radius `R` is bored through along a diameter, and a
ring of the height `h` remains. Its volume is `πh³/6`, whatever `R` is. -/
theorem ex_ring {R h : ℝ} (hh : 0 ≤ h) (hR : h ≤ 2 * R) :
    volume.real {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      R ^ 2 - h ^ 2 / 4 < p.1 ^ 2 + p.2.1 ^ 2} = π * h ^ 3 / 6 := by
  have h0 : 0 ≤ R ^ 2 - h ^ 2 / 4 := by nlinarith
  have hz : ∀ z ∈ Icc (-(h / 2)) (h / 2), z ^ 2 ≤ h ^ 2 / 4 := by
    intro z hz
    nlinarith [hz.1, hz.2]
  have hz' : ∀ z ∈ Icc (-(h / 2)) (h / 2), 0 ≤ R ^ 2 - z ^ 2 := by
    intro z h1
    linarith [hz z h1]
  have hab : -(h / 2) ≤ h / 2 := by linarith
  have hB := revolution_volume (ρ := fun z => √(R ^ 2 - z ^ 2)) hab
    (Continuous.continuousOn (by fun_prop)) (fun _ _ => Real.sqrt_nonneg _)
  have hC := revolution_volume (ρ := fun _ => √(R ^ 2 - h ^ 2 / 4)) hab
    (Continuous.continuousOn (by fun_prop)) (fun _ _ => Real.sqrt_nonneg _)
  set B := {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (-(h / 2)) (h / 2) ∧
    p.1 ^ 2 + p.2.1 ^ 2 ≤ √(R ^ 2 - p.2.2 ^ 2) ^ 2} with hBdef
  set C := {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (-(h / 2)) (h / 2) ∧
    p.1 ^ 2 + p.2.1 ^ 2 ≤ √(R ^ 2 - h ^ 2 / 4) ^ 2} with hCdef
  have h1 : {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 ∧
      R ^ 2 - h ^ 2 / 4 < p.1 ^ 2 + p.2.1 ^ 2} = B \ C := by
    ext p
    simp only [hBdef, hCdef, Set.mem_sdiff, mem_ofPred_eq, not_and, not_le,
      Real.sq_sqrt h0]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : p.2.2 ^ 2 ≤ (h / 2) ^ 2 := by nlinarith
      have h4 := abs_le.1 (abs_le_of_sq_le_sq h3 (by linarith))
      refine ⟨⟨h4, ?_⟩, fun _ => h2⟩
      rw [Real.sq_sqrt (hz' _ h4)]
      linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [Real.sq_sqrt (hz' _ h1)] at h2
      exact ⟨by linarith, h3 h1⟩
  have h2 : C ⊆ B := by
    rintro p ⟨h1, h2⟩
    refine ⟨h1, h2.trans ?_⟩
    rw [Real.sq_sqrt h0, Real.sq_sqrt (hz' _ h1)]
    linarith [hz _ h1]
  have h3 : MeasurableSet C := by
    have : IsClosed C := by
      refine IsClosed.and (isClosed_Icc.preimage (by fun_prop)) ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
    exact this.measurableSet
  have h4 : volume B ≠ ⊤ := by
    have h5 : B ⊆ Icc (-|R|) |R| ×ˢ Icc (-|R|) |R| ×ˢ Icc (-|R|) |R| := by
      rintro p ⟨h1, h2⟩
      rw [Real.sq_sqrt (hz' _ h1)] at h2
      refine ⟨abs_le.1 ?_, abs_le.1 ?_, abs_le.1 ?_⟩ <;>
        exact sq_le_sq.1 (by
          nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2])
    exact ((measure_mono h5).trans_lt (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)).measure_lt_top).ne
  have h5 : volume.real (B \ C) = volume.real B - volume.real C := by
    have h6 := measureReal_union (μ := volume) (s₁ := B \ C) (s₂ := C)
      disjoint_sdiff_left h3 (measure_ne_top_of_subset sdiff_subset h4)
      (measure_ne_top_of_subset h2 h4)
    rw [sdiff_union_of_subset h2] at h6
    linarith
  have h6 : ∫ z in (-(h / 2))..(h / 2), π * √(R ^ 2 - z ^ 2) ^ 2 =
      π * (R ^ 2 * h - h ^ 3 / 12) := by
    have h7 : ∀ z ∈ uIcc (-(h / 2)) (h / 2), π * √(R ^ 2 - z ^ 2) ^ 2 =
        π * (R ^ 2 - z ^ 2) := by
      intro z h1
      rw [uIcc_of_le hab] at h1
      rw [Real.sq_sqrt (hz' _ h1)]
    rw [intervalIntegral.integral_congr h7,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
    simp
    ring
  rw [h1, h5, hB, hC, h6]
  simp only [Real.sq_sqrt h0, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exercise 4. A thin hollow ball. The rings of the sphere at the angle `θ`
from the axis have the radius `R sin θ` and the area `2πR² sin θ dθ`; the sum
of their moments is `8πR⁴/3`, and the moment of the hollow ball of mass `M` is
`2MR²/3`. The same number is the derivative of `8πR⁵/15`: a full ball grows by
thin shells. Rolling down from one metre it reaches `3.43 m/s`. -/
theorem ex_hollow {R : ℝ} (hR : 0 < R) (M : ℝ) :
    ∫ θ in 0..π, (R * sin θ) ^ 2 * (2 * π * R ^ 2 * sin θ) =
      8 / 3 * π * R ^ 4 ∧
    HasDerivAt (fun R => 8 / 15 * π * R ^ 5) (8 / 3 * π * R ^ 4) R ∧
    HasDerivAt (fun R => 4 / 3 * π * R ^ 3) (4 * π * R ^ 2) R ∧
    M / (4 * π * R ^ 2) * (8 / 3 * π * R ^ 4) = 2 / 3 * M * R ^ 2 ∧
    |√(2 * 9.81 * 1 / (1 + 2 / 3)) - 3.43| < 0.005 := by
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∀ θ : ℝ, (R * sin θ) ^ 2 * (2 * π * R ^ 2 * sin θ) =
        2 * π * R ^ 4 * sin θ ^ (2 * 1 + 1) := fun θ => by ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_sin_pow_odd]
    norm_num
    ring
  · refine ((hasDerivAt_pow 5 R).const_mul (8 / 15 * π)).congr_deriv ?_
    norm_num
    ring
  · refine ((hasDerivAt_pow 3 R).const_mul (4 / 3 * π)).congr_deriv ?_
    norm_num
    ring
  · field_simp
    ring
  · have h1 : (3.4310 : ℝ) < √(2 * 9.81 * 1 / (1 + 2 / 3)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : √(2 * 9.81 * 1 / (1 + 2 / 3)) < (3.4311 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_lt]
    constructor <;> linarith

/-- Exercise 5. With the area element `dx dy/y²` the region above the unit
half-circle and between the lines `x = ±1` has the area `π`, although it has
no upper end: it is an ideal triangle of the hyperbolic plane. -/
theorem ex_ideal :
    (∀ x ∈ Ioo (-1 : ℝ) 1,
      ∫ y in Ioi √(1 - x ^ 2), 1 / y ^ 2 = 1 / √(1 - x ^ 2)) ∧
    ∫ x in (-1 : ℝ)..1, ∫ y in Ioi √(1 - x ^ 2), 1 / y ^ 2 = π := by
  have h1 : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ∫ y in Ioi √(1 - x ^ 2), 1 / y ^ 2 = 1 / √(1 - x ^ 2) := by
    intro x hx
    have h2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h3 := integral_Ioi_rpow_of_lt (a := -2) (by norm_num)
      (Real.sqrt_pos.2 h2)
    have h4 : ∫ y in Ioi √(1 - x ^ 2), 1 / y ^ 2 =
        ∫ y in Ioi √(1 - x ^ 2), y ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have : 0 < y := (Real.sqrt_pos.2 h2).trans hy
      rw [Real.rpow_neg this.le]
      norm_num
    rw [h4, h3]
    have h5 : (-2 + 1 : ℝ) = -1 := by norm_num
    rw [h5, Real.rpow_neg_one]
    simp
  refine ⟨h1, ?_⟩
  have h2 : ∫ x in (-1 : ℝ)..1, ∫ y in Ioi √(1 - x ^ 2), 1 / y ^ 2 =
      ∫ x in (-1 : ℝ)..1, 1 / √(1 - x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h1
  rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    Real.continuous_arcsin.continuousOn
    (fun x hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne)]
  · rw [Real.arcsin_one, Real.arcsin_neg_one]
    ring
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 ?_
    exact intervalIntegral.integrableOn_deriv_of_nonneg
      Real.continuous_arcsin.continuousOn
      (fun x hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne)
      (fun x _ => by positivity)

/-- Exercise 6. In a mine. The derivative of `g(r) = G M(r)/r²` is
`4πG (ρ(r) - 2/3 ρ̄(r))`, where `ρ̄(r)` is the mean density of the part below.
In a homogeneous ball it is positive, so on the way down the weight falls. At
the surface of the Earth `2.7` is less than two thirds of `5.51`: there the
weight grows on the way down. -/
theorem ex_mine {G : ℝ} (hG : 0 < G) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun r => G * (4 * π * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r ^ 2)
      (4 * π * G * (ρ r - 2 / 3 * ((4 * π * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) /
        (4 / 3 * π * r ^ 3)))) r ∧
    (∀ m : ℝ, 0 < m → 0 < 4 * π * G * (m - 2 / 3 * m)) ∧
    4 * π * G * (2.7 - 2 / 3 * 5.51) < 0 := by
  have hpi := pi_pos
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · have c1 : Continuous fun s => s ^ 2 * ρ s := by fun_prop
    have h1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s)
        (r ^ 2 * ρ r) r :=
      intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _)
        (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt
    have h2 := (((h1.const_mul (4 * π)).const_mul G).div (hasDerivAt_pow 2 r)
      (by positivity))
    refine h2.congr_deriv ?_
    field_simp
    ring
  · have : m - 2 / 3 * m = m / 3 := by ring
    rw [this]
    positivity
  · refine mul_neg_of_pos_of_neg (by positivity) (by norm_num)

end IntroMultiple
