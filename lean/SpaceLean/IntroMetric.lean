/-
Metric spaces and compactness
(lesson `metric_spaces_compactness`).

* Distances: the definition (`IsMetric`), the same as Mathlib's
  (`metric_iff`), norms, the city block, Euclid and the maximum on `ℝⁿ`
  (`three_metrics`), the great circles (`sphere_metric`), the largest
  difference of two functions (`function_metric`), and the king of chess
  (`king_moves`).
* Open and closed sets, closure and boundary, convergence, continuity in four
  ways (`continuity_four_ways`), sets given by equations, and uniform
  convergence as convergence in a metric (`uniform_convergence`).
* Completeness, and Banach's fixed point theorem with its two bounds, proved
  by the geometric series (`banach`); the map of a city laid on its ground;
  the fixed point of the cosine with verified digits (`cos_fixed_point`,
  `cos_table`, `cos_steps`) and the factor of one step
  (`rate_is_derivative`); a counterexample for each hypothesis.
* Differential equations: the equation as a fixed point
  (`integral_equation`), the theorem of Picard and Lindelöf
  (`picard_lindelof`), the error of Picard's iterations (`picard_error`),
  the solution on the whole interval when the Lipschitz condition holds for
  all `y` (`picard_global`, `linear_system`), the series of `eˣ`
  (`picard_exponential`), and what happens without the condition.
* Compactness by subsequences and by covers (`two_definitions`), closed and
  bounded sets (`heine_borel`), rotations against shears and squeezes, the
  unit ball of `ℓ²`, and what a compact set gives: the largest value, one `δ`
  for all points, the nearest point, a continuous inverse.
* Connectedness: intervals, images, the integer that cannot jump
  (`integer_is_constant`), the mirror that cannot be reached
  (`mirror_unreachable`), paths, the curve `sin (1/x)` (`sine_curve`), and
  why a segment is not a square (`segment_not_square`).
* All norms on `ℝⁿ` are equivalent (`norms_equivalent`), with the constants
  for the three norms (`norm_chain`, `best_constants`).
* The answers of the six exercises (`ex_…`).

The theorems are stated for Mathlib's `MetricSpace`, with the distance `dist`.
`T^[n] x` is the `n`-th iterate `T (T (… x))`, `ball p r` the open ball, and
`Tendsto u atTop (𝓝 p)` says that the sequence `u` tends to `p`.
-/
import Mathlib

namespace IntroMetric

open Filter Topology Set Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ## Distances -/

/-- The definition of a metric (a distance) on a set `X`: it is never
negative, it is zero exactly for equal points, it is symmetric, and it
satisfies the triangle inequality. -/
def IsMetric {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
  (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- The definition of the lesson is Mathlib's: `d` is a metric exactly when
it is the distance `dist` of a structure `MetricSpace X`. So the theorems
below, stated for `MetricSpace`, hold for every metric of the lesson. -/
theorem metric_iff {X : Type*} (d : X → X → ℝ) :
    IsMetric d ↔ ∃ m : MetricSpace X, ∀ x y, m.dist x y = d x y := by
  constructor
  · intro h
    exact ⟨{ dist := d
             dist_self := fun x => (h.2.1 x x).2 rfl
             dist_comm := h.2.2.1
             dist_triangle := h.2.2.2
             eq_of_dist_eq_zero := fun {x y} hxy => (h.2.1 x y).1 hxy },
      fun _ _ => rfl⟩
  · rintro ⟨m, hm⟩
    simp only [IsMetric, ← hm]
    exact ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm,
      dist_triangle⟩

/-- Every subset of a metric space is a metric space with the same
distance. -/
theorem subset_metric {X : Type*} {d : X → X → ℝ} (h : IsMetric d)
    (A : Set X) : IsMetric fun x y : A => d x y :=
  ⟨fun x y => h.1 x y, fun x y => (h.2.1 x y).trans Subtype.ext_iff.symm,
    fun x y => h.2.2.1 x y, fun x y z => h.2.2.2 x y z⟩

/-- A distance changes no faster than its points move: two sides of a
triangle differ by at most the third, `|d(x, z) - d(y, z)| ≤ d(x, y)`. -/
theorem distance_changes_slowly {X : Type*} [MetricSpace X] (x y z : X) :
    |dist x z - dist y z| ≤ dist x y :=
  abs_dist_sub_le x y z

/-- The definition of a norm on a real vector space. -/
def IsNorm {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ (c : ℝ) x, N (c • x) = |c| * N x) ∧ ∀ x y, N (x + y) ≤ N x + N y

/-- Every norm gives a metric, `d(x, y) = ‖x - y‖`. -/
theorem norm_gives_metric {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : E → ℝ} (h : IsNorm N) : IsMetric fun x y => N (x - y) := by
  refine ⟨fun x y => h.1 _, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · rw [h.2.1, sub_eq_zero]
  · have := h.2.2.1 (-1) (x - y)
    rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at this
    exact this.symm
  · have := h.2.2.2 (x - y) (y - z)
    rwa [sub_add_sub_cancel] at this

/-- The city-block norm of `ℝⁿ`, `|x₁| + … + |xₙ|`. -/
def norm1 {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

/-- Euclid's norm of `ℝⁿ`, `√(x₁² + … + xₙ²)`. -/
noncomputable def norm2 {n : ℕ} (x : Fin n → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- The maximum norm of `ℝⁿ`, the largest of the numbers `|xₖ|`. -/
noncomputable def normMax {n : ℕ} (x : Fin n → ℝ) : ℝ := ⨆ i, |x i|

/-- The maximum norm is a norm of Mathlib, the one of `Fin n → ℝ`. -/
private theorem normMax_eq {n : ℕ} (x : Fin n → ℝ) : normMax x = ‖x‖ := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · rw [normMax, Real.iSup_of_isEmpty, Subsingleton.elim x 0, norm_zero]
  · refine le_antisymm (ciSup_le fun i => norm_le_pi_norm x i) ?_
    refine (pi_norm_le_iff_of_nonempty _).2 fun i => ?_
    exact le_ciSup (f := fun i => |x i|) (Set.finite_range _).bddAbove i

/-- Euclid's norm is the norm of Mathlib's `EuclideanSpace`. -/
private theorem norm2_eq {n : ℕ} (x : Fin n → ℝ) :
    norm2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq, norm2]
  simp

/-- For `n ≥ 1` the number `normMax x` is really one of the `|xₖ|`, and none
of them is larger. -/
theorem normMax_is_max {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (∀ i, |x i| ≤ normMax x) ∧ ∃ i, normMax x = |x i| := by
  refine ⟨le_ciSup (f := fun i => |x i|) (Set.finite_range _).bddAbove, ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |x i|)
  exact ⟨i, hi.symm⟩

/-- The city block, Euclid and the maximum: all three are norms on `ℝⁿ`. -/
theorem three_norms (n : ℕ) :
    IsNorm (norm1 (n := n)) ∧ IsNorm (norm2 (n := n)) ∧
    IsNorm (normMax (n := n)) := by
  refine ⟨⟨fun x => Finset.sum_nonneg fun i _ => abs_nonneg _, fun x => ?_,
    fun c x => ?_, fun x y => ?_⟩, ⟨fun x => Real.sqrt_nonneg _, fun x => ?_,
    fun c x => ?_, fun x y => ?_⟩, ⟨fun x => ?_, fun x => ?_, fun c x => ?_,
    fun x y => ?_⟩⟩
  · rw [norm1, Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _]
    simp [funext_iff]
  · simp [norm1, abs_mul, Finset.mul_sum]
  · rw [norm1, norm1, norm1, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _
  · rw [norm2_eq, norm_eq_zero]
    exact ⟨fun h => by simpa using congrArg WithLp.ofLp h,
      fun h => by simp [h]⟩
  · rw [norm2_eq, norm2_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  · rw [norm2_eq, norm2_eq, norm2_eq, WithLp.toLp_add]
    exact norm_add_le _ _
  · rw [normMax_eq]; exact norm_nonneg _
  · rw [normMax_eq, norm_eq_zero]
  · rw [normMax_eq, normMax_eq, norm_smul, Real.norm_eq_abs]
  · rw [normMax_eq, normMax_eq, normMax_eq]; exact norm_add_le _ _

/-- The three distances of `ℝⁿ` are metrics:
`√(∑ (xₖ - yₖ)²)`, `∑ |xₖ - yₖ|` and `max |xₖ - yₖ|`. -/
theorem three_metrics (n : ℕ) :
    IsMetric (fun x y : Fin n → ℝ => √(∑ i, (x i - y i) ^ 2)) ∧
    IsMetric (fun x y : Fin n → ℝ => ∑ i, |x i - y i|) ∧
    IsMetric (fun x y : Fin n → ℝ => ⨆ i, |x i - y i|) :=
  ⟨norm_gives_metric (three_norms n).2.1, norm_gives_metric (three_norms n).1,
    norm_gives_metric (three_norms n).2.2⟩

open scoped RealInnerProductSpace in
/-- **The distance along great circles** on the unit sphere of a Euclidean
space of any dimension, `d(p, q) = arccos ⟨p, q⟩`, is a metric. -/
theorem sphere_metric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsMetric fun p q : sphere (0 : E) 1 =>
      Real.arccos ⟪(p : E), (q : E)⟫ := by
  have h1 (p : sphere (0 : E) 1) : ‖(p : E)‖ = 1 := by simp
  have h2 (p q : sphere (0 : E) 1) : Real.arccos ⟪(p : E), (q : E)⟫ =
      InnerProductGeometry.angle (p : E) q := by
    rw [InnerProductGeometry.angle, h1, h1, mul_one, div_one]
  refine ⟨fun p q => Real.arccos_nonneg _, fun p q => ?_, fun p q => ?_,
    fun p q r => ?_⟩
  · rw [Real.arccos_eq_zero]
    constructor
    · intro h
      have h3 : ⟪(p : E), (q : E)⟫ = 1 := le_antisymm
        (by simpa [h1] using real_inner_le_norm (p : E) q) h
      exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (h1 p) (h1 q)).1 h3)
    · rintro rfl
      rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · simp only [real_inner_comm]
  · simp only [h2]
    exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- **The largest difference** of two continuous functions on `[a, b]` is a
metric; the maximum is attained, and it is the distance of Mathlib's space
`C(Icc a b, ℝ)`. -/
theorem function_metric {a b : ℝ} (hab : a ≤ b) :
    IsMetric (fun f g : C(Icc a b, ℝ) => ⨆ t, |f t - g t|) ∧
    (∀ f g : C(Icc a b, ℝ), dist f g = ⨆ t, |f t - g t|) ∧
    ∀ f g : C(Icc a b, ℝ), ∃ s, ∀ t, |f t - g t| ≤ |f s - g s| := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  have h (f g : C(Icc a b, ℝ)) : dist f g = ⨆ t, |f t - g t| := by
    simp [ContinuousMap.dist_eq_iSup, Real.dist_eq]
  refine ⟨?_, h, fun f g => ?_⟩
  · simp only [← h]
    exact ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm,
      dist_triangle⟩
  · obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (f := fun t => |f t - g t|) (by fun_prop)
    exact ⟨s, fun t => hs (mem_univ t)⟩

/-- The largest absolute value is a norm on the vector space of the
continuous functions on `[a, b]`; the metric above comes from it. -/
theorem function_norm {a b : ℝ} (hab : a ≤ b) :
    IsNorm fun f : C(Icc a b, ℝ) => ⨆ t, |f t| := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  have h (f : C(Icc a b, ℝ)) : ⨆ t, |f t| = ‖f‖ := by
    simp [ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs]
  simp only [IsNorm, h]
  exact ⟨norm_nonneg, fun _ => norm_eq_zero, fun c f => norm_smul c f,
    norm_add_le⟩

/-- **The chessboard**, from the corner a1 to the corner h8: a bird flies
`7√2 = 9.899…` squares, a taxi drives `14`, the king needs `7`. -/
theorem chessboard : norm2 ![7, 7] = 7 * √2 ∧ norm1 ![7, 7] = 14 ∧
    normMax ![7, 7] = 7 ∧ 9.899 < 7 * √2 ∧ 7 * √2 < 9.9 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  refine ⟨?_, ?_, ?_, by nlinarith, by nlinarith⟩
  · rw [norm2, Fin.sum_univ_two]
    have : ((![7, 7] : Fin 2 → ℝ) 0 ^ 2 + (![7, 7] : Fin 2 → ℝ) 1 ^ 2) =
      7 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · rw [norm1, Fin.sum_univ_two]; norm_num
  · obtain ⟨-, i, hi⟩ := normMax_is_max (![7, 7] : Fin 2 → ℝ)
    rw [hi]; fin_cases i <;> norm_num

/-- **The king counts the maximum metric**: the king of chess goes from the
origin to the square `m` in `n` moves (a move changes each coordinate by at
most one, and waiting is allowed) exactly when `max(|m₁|, |m₂|) ≤ n`. -/
theorem king_moves (m : ℤ × ℤ) (n : ℕ) :
    (∃ p : ℕ → ℤ × ℤ, p 0 = 0 ∧ p n = m ∧
      ∀ k, |(p (k + 1)).1 - (p k).1| ≤ 1 ∧ |(p (k + 1)).2 - (p k).2| ≤ 1) ↔
    max |m.1| |m.2| ≤ n := by
  constructor
  · rintro ⟨p, h0, hn, hp⟩
    have key : ∀ k : ℕ, |(p k).1| ≤ k ∧ |(p k).2| ≤ k := by
      intro k
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have h := hp k
        simp only [abs_le] at ih h ⊢
        push_cast
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> lia
    rw [← hn]
    exact max_le (key n).1 (key n).2
  · intro h
    obtain ⟨h1, h2⟩ := max_le_iff.1 h
    refine ⟨fun k => (max (-(k : ℤ)) (min k m.1), max (-(k : ℤ)) (min k m.2)),
      by ext <;> simp, ?_, fun k => ?_⟩
    · rw [abs_le] at h1 h2
      ext <;> simp <;> lia
    · push_cast
      constructor <;> rw [abs_le] <;> constructor <;> lia

/-! ## Balls, open sets, closed sets -/

/-- The definition of an open set: with each of its points it contains a
ball around that point. -/
theorem open_iff_balls {U : Set X} :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U :=
  Metric.isOpen_iff

/-- **A ball is open**: if `d(y, x) < r`, then the ball around `y` of the
radius `r - d(y, x)` lies in the ball around `x` of the radius `r`. -/
theorem ball_open (x : X) (r : ℝ) :
    IsOpen (ball x r) ∧
    ∀ y ∈ ball x r, 0 < r - dist y x ∧ ball y (r - dist y x) ⊆ ball x r := by
  refine ⟨isOpen_ball, fun y hy => ⟨sub_pos.2 hy, fun z hz => ?_⟩⟩
  rw [mem_ball] at hz ⊢
  linarith [dist_triangle z y x]

/-- **The open sets of a metric space**: the empty set and the whole space
are open, every union of open sets is open, and so is the intersection of
two of them. These are the axioms of a topological space. -/
theorem open_sets : IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) ∧
    (∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → IsOpen (⋃₀ S)) ∧
    ∀ U V : Set X, IsOpen U → IsOpen V → IsOpen (U ∩ V) :=
  ⟨isOpen_empty, isOpen_univ, fun _ h => isOpen_sUnion h,
    fun _ _ hU hV => hU.inter hV⟩

/-- An infinite intersection of open sets need not be open: the intervals
`(-1/n, 1/n)`, `n = 1, 2, …`, have only the point `0` in common. -/
theorem infinite_intersection :
    (⋂ n : ℕ, Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} ∧
    ¬ IsOpen ({0} : Set ℝ) := by
  constructor
  · ext x
    simp only [mem_iInter, mem_Ioo, mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      have := abs_lt.2 ⟨(h n).1, (h n).2⟩
      linarith
    · rintro rfl n
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, this⟩
  · exact not_isOpen_singleton (0 : ℝ)

/-- A closed set (the complement of an open set) is a set that contains the
limits of its convergent sequences. -/
theorem closed_iff_limits {A : Set X} :
    (IsClosed A ↔ IsOpen Aᶜ) ∧
    (IsClosed A ↔ ∀ (u : ℕ → X) (p : X), (∀ n, u n ∈ A) →
      Tendsto u atTop (𝓝 p) → p ∈ A) :=
  ⟨isOpen_compl_iff.symm, fun h _ _ hu hp =>
    h.mem_of_tendsto hp (Eventually.of_forall hu), fun h =>
    isSeqClosed_iff_isClosed.1 fun _ _ hu hp => h _ _ hu hp⟩

/-- **The closure** of `A` consists of the limits of sequences of points of
`A`, and it is the smallest closed set that contains `A`. -/
theorem closure_is (A : Set X) :
    (∀ p, p ∈ closure A ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 p)) ∧
    A ⊆ closure A ∧ IsClosed (closure A) ∧
    ∀ C, IsClosed C → A ⊆ C → closure A ⊆ C :=
  ⟨fun _ => mem_closure_iff_seq_limit, subset_closure, isClosed_closure,
    fun _ hC hA => closure_minimal hA hC⟩

/-- **The boundary** of `A`: every ball around the point meets `A` and also
the complement of `A`. -/
theorem boundary_iff (A : Set X) (p : X) :
    p ∈ frontier A ↔
      ∀ r > 0, (ball p r ∩ A).Nonempty ∧ (ball p r ∩ Aᶜ).Nonempty := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff,
    Metric.mem_closure_iff, Metric.mem_closure_iff]
  constructor
  · rintro ⟨h1, h2⟩ r hr
    obtain ⟨a, ha, h3⟩ := h1 r hr
    obtain ⟨b, hb, h4⟩ := h2 r hr
    exact ⟨⟨a, mem_ball'.2 h3, ha⟩, ⟨b, mem_ball'.2 h4, hb⟩⟩
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨a, ha, h3⟩ := (h r hr).1
      exact ⟨a, h3, mem_ball'.1 ha⟩
    · obtain ⟨a, ha, h3⟩ := (h r hr).2
      exact ⟨a, h3, mem_ball'.1 ha⟩

/-- The interval `[0, 1)` is neither open nor closed; its closure is
`[0, 1]` and its boundary consists of `0` and `1`. -/
theorem half_open_interval : ¬ IsOpen (Ico (0 : ℝ) 1) ∧
    ¬ IsClosed (Ico (0 : ℝ) 1) ∧ closure (Ico (0 : ℝ) 1) = Icc 0 1 ∧
    frontier (Ico (0 : ℝ) 1) = {0, 1} := by
  have h1 := closure_Ico (zero_ne_one (α := ℝ))
  have h2 := interior_Ico (a := (0 : ℝ)) (b := 1)
  have h3 := frontier_Ico (zero_lt_one (α := ℝ))
  refine ⟨fun h => ?_, fun h => ?_, h1, h3⟩
  · have h4 : (0 : ℝ) ∈ interior (Ico (0 : ℝ) 1) := by
      rw [h.interior_eq]; norm_num
    rw [h2] at h4
    exact lt_irrefl _ h4.1
  · have h4 : (1 : ℝ) ∈ Ico (0 : ℝ) 1 := by
      rw [← h.closure_eq, h1]; norm_num
    exact lt_irrefl _ h4.2

/-- In `ℤ`, with the distance `|m - n|`, the ball of radius `1` around `n`
is `{n}`; so every set of integers is open, and every one is closed. -/
theorem integers_discrete :
    (∀ m n : ℤ, dist m n = |(m : ℝ) - n|) ∧ (∀ n : ℤ, ball n 1 = {n}) ∧
    ∀ A : Set ℤ, IsOpen A ∧ IsClosed A := by
  refine ⟨Int.dist_eq, fun n => ?_, fun A =>
    ⟨isOpen_discrete A, isClosed_discrete A⟩⟩
  ext m
  rw [mem_ball, Int.dist_eq, mem_singleton_iff]
  constructor
  · intro h
    have h1 : |m - n| < 1 := by exact_mod_cast h
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)
  · rintro rfl; simp

/-! ## Convergence and continuity -/

/-- Two different points of a metric space have disjoint balls around them,
for instance with half their distance as the radius (Hausdorff's property).
So a sequence has at most one limit. -/
theorem disjoint_balls {p q : X} (h : p ≠ q) : 0 < dist p q / 2 ∧
    Disjoint (ball p (dist p q / 2)) (ball q (dist p q / 2)) :=
  ⟨half_pos (dist_pos.2 h), ball_disjoint_ball (by linarith)⟩

/-- **Convergence**: `xₙ → p` means that the numbers `d(xₙ, p)` tend to `0`;
with `ε`: from some `N` on they are all below `ε`. The limit is unique. -/
theorem convergence_iff (u : ℕ → X) (p : X) :
    (Tendsto u atTop (𝓝 p) ↔
      Tendsto (fun n => dist (u n) p) atTop (𝓝 0)) ∧
    (Tendsto u atTop (𝓝 p) ↔
      ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) p < ε) ∧
    ∀ q, Tendsto u atTop (𝓝 p) → Tendsto u atTop (𝓝 q) → p = q :=
  ⟨tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop,
    fun _ hp hq => tendsto_nhds_unique hp hq⟩

/-- **Continuity in four ways.** For a map between metric spaces the four
statements are equivalent: the definition with `ε` and `δ`; convergent
sequences go to convergent sequences; the preimage of every open set is
open; the preimage of every closed set is closed. -/
theorem continuity_four_ways (f : X → Y) : List.TFAE [
    ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dist y x < δ → dist (f y) (f x) < ε,
    ∀ (u : ℕ → X) (p : X), Tendsto u atTop (𝓝 p) →
      Tendsto (fun n => f (u n)) atTop (𝓝 (f p)),
    ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V),
    ∀ C : Set Y, IsClosed C → IsClosed (f ⁻¹' C)] := by
  tfae_have 1 ↔ 3 := by
    rw [← continuous_def]; exact Metric.continuous_iff.symm
  tfae_have 2 ↔ 3 := by
    rw [← continuous_def]
    exact ⟨fun h => continuous_iff_seqContinuous.2 fun u p hu => h u p hu,
      fun h u p hu => (h.tendsto p).comp hu⟩
  tfae_have 3 ↔ 4 := by
    rw [← continuous_def, continuous_iff_isClosed]
  tfae_finish

/-- Equations and inequalities between continuous functions: `f(x) = c` and
`f(x) ≤ c` describe closed sets, `f(x) < c` and `f(x) ≠ c` open ones. -/
theorem sets_by_equations {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    IsClosed {x | f x = c} ∧ IsClosed {x | f x ≤ c} ∧
    IsOpen {x | f x < c} ∧ IsOpen {x | f x ≠ c} :=
  ⟨isClosed_eq hf continuous_const, isClosed_le hf continuous_const,
    isOpen_lt hf continuous_const, isOpen_ne_fun hf continuous_const⟩

/-- The invertible matrices form an open set, because the determinant is
continuous: a matrix that is near enough to an invertible one is
invertible. -/
theorem invertible_open (n : ℕ) :
    IsOpen {A : Matrix (Fin n) (Fin n) ℝ | A.det ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

/-- **Uniform convergence is convergence in the metric of the largest
difference** (continuous functions on `[a, b]`). -/
theorem uniform_convergence {a b : ℝ} (hab : a ≤ b)
    (u : ℕ → C(Icc a b, ℝ)) (f : C(Icc a b, ℝ)) :
    (Tendsto u atTop (𝓝 f) ↔
      Tendsto (fun n => ⨆ t, |u n t - f t|) atTop (𝓝 0)) ∧
    (Tendsto u atTop (𝓝 f) ↔
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t, |u n t - f t| < ε) := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq]
  · rw [Metric.tendsto_atTop]
    refine forall₂_congr fun ε hε => ?_
    simp only [ContinuousMap.dist_lt_iff hε, Real.dist_eq]

/-! ## Completeness -/

/-- **Cauchy sequences and complete spaces** in the words of the lesson: the
terms of a Cauchy sequence come arbitrarily near to one another; a space is
complete when each of its Cauchy sequences has a limit in it. Every
convergent sequence is a Cauchy sequence. -/
theorem complete_iff :
    (∀ u : ℕ → X, CauchySeq u ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε) ∧
    (CompleteSpace X ↔
      ∀ u : ℕ → X, CauchySeq u → ∃ p, Tendsto u atTop (𝓝 p)) ∧
    ∀ (u : ℕ → X) (p : X), Tendsto u atTop (𝓝 p) → CauchySeq u :=
  ⟨fun _ => Metric.cauchySeq_iff, ⟨fun _ _ hu =>
    cauchySeq_tendsto_of_complete hu, Metric.complete_of_cauchySeq_tendsto⟩,
    fun _ _ hu => hu.cauchySeq⟩

/-- **`ℝⁿ` with Euclid's distance is complete.** -/
theorem space_complete (n : ℕ) : CompleteSpace (EuclideanSpace ℝ (Fin n)) :=
  inferInstance

/-- In a complete space a set is complete exactly when it is closed. -/
theorem closed_complete [CompleteSpace X] (A : Set X) :
    CompleteSpace A ↔ IsClosed A :=
  completeSpace_coe_iff_isComplete.trans
    ⟨fun h => h.isClosed, fun h => h.isComplete⟩

/-- **The continuous functions on `[a, b]`** with values in `ℝ`, in `ℝⁿ` or in
any complete normed space `E`, with the largest difference as the distance,
form a complete space. -/
theorem functions_complete (a b : ℝ) (E : Type*) [NormedAddCommGroup E]
    [CompleteSpace E] : CompleteSpace C(Icc a b, E) ∧
    ∀ f g : C(Icc a b, E), dist f g = ⨆ t, ‖f t - g t‖ := by
  refine ⟨inferInstance, fun f g => ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_eq_iSup_norm]
  rfl

/-- The interval `(0, 1]` is not complete: `1, 1/2, 1/3, …` is a Cauchy
sequence in it, and its limit `0` is missing. -/
theorem half_open_not_complete : ¬ CompleteSpace (Ioc (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1) ∧
    CauchySeq (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∧
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun hc => ?_, fun n => ⟨by positivity, ?_⟩, h.cauchySeq, h⟩
  · have h1 := (closed_complete (Ioc (0 : ℝ) 1)).1 hc
    have h2 : (0 : ℝ) ∈ Ioc (0 : ℝ) 1 := by
      rw [← h1.closure_eq, closure_Ioc zero_ne_one]
      norm_num
    exact lt_irrefl _ h2.1
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ## Banach's fixed point theorem -/

/-- The first step of the proof: if `T` shrinks all distances by the factor
`q`, then two neighbouring iterates are at most `qⁿ d(x₀, x₁)` apart. -/
theorem neighbours_shrink {T : X → X} {q : ℝ} (hq0 : 0 ≤ q)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y) (x₀ : X) (n : ℕ) :
    dist (T^[n] x₀) (T^[n + 1] x₀) ≤ q ^ n * dist x₀ (T x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T (n + 1)]
    calc _ ≤ q * dist (T^[n] x₀) (T^[n + 1] x₀) := hT _ _
      _ ≤ q * (q ^ n * dist x₀ (T x₀)) := by gcongr
      _ = q ^ (n + 1) * dist x₀ (T x₀) := by ring

/-- The second step, the geometric series: any later iterate is at most
`qⁿ/(1 - q) · d(x₀, x₁)` away from the `n`-th one. -/
theorem later_iterates {T : X → X} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y) (x₀ : X) (n k : ℕ) :
    dist (T^[n] x₀) (T^[n + k] x₀) ≤ q ^ n / (1 - q) * dist x₀ (T x₀) := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : dist (T^[n] x₀) (T^[n + k] x₀) ≤
      ∑ i ∈ Finset.range k, q ^ (n + i) * dist x₀ (T x₀) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (dist_triangle _ (T^[n + k] x₀) _).trans
        (add_le_add ih (neighbours_shrink hq0 hT x₀ (n + k)))
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  simp only [pow_add]
  rw [← Finset.mul_sum, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 n)
  rw [geom_sum_eq hq.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
  gcongr
  linarith [pow_nonneg hq0 k]

/-- **Banach's fixed point theorem.** Let `X` be a complete metric space
that is not empty, and let `T : X → X` satisfy
`d(T x, T y) ≤ q d(x, y)` for all `x, y` with a number `q < 1`. Then `T` has
exactly one fixed point `p`; from every start `x₀` the iterates
`xₙ₊₁ = T xₙ` converge to it, and
`d(xₙ, p) ≤ qⁿ/(1 - q) · d(x₀, x₁)`,
`d(xₙ₊₁, p) ≤ q/(1 - q) · d(xₙ, xₙ₊₁)`. -/
theorem banach [CompleteSpace X] [Nonempty X] {T : X → X} {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y) :
    ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧
      ∀ x₀, Tendsto (fun n => T^[n] x₀) atTop (𝓝 p) ∧
        (∀ n, dist (T^[n] x₀) p ≤ q ^ n / (1 - q) * dist x₀ (T x₀)) ∧
        ∀ n, dist (T^[n + 1] x₀) p ≤
          q / (1 - q) * dist (T^[n] x₀) (T^[n + 1] x₀) := by
  have h1 : 0 < 1 - q := by linarith
  have hc : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := ⟨q, hq0⟩) hT).continuous
  have huniq : ∀ x y, T x = x → T y = y → x = y := by
    intro x y hx hy
    have h2 := hT x y
    rw [hx, hy] at h2
    exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])
  -- every sequence of iterates converges to a fixed point
  have hlim : ∀ x₀, ∃ p, T p = p ∧
      Tendsto (fun n => T^[n] x₀) atTop (𝓝 p) := by
    intro x₀
    have hcau : CauchySeq fun n => T^[n] x₀ := by
      refine cauchySeq_of_le_geometric q (dist x₀ (T x₀)) hq fun n => ?_
      rw [mul_comm]
      exact neighbours_shrink hq0 hT x₀ n
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨p, tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 hp),
      hp⟩
    have := (hc.tendsto p).comp hp
    refine this.congr fun n => ?_
    exact (Function.iterate_succ_apply' T n x₀).symm
  obtain ⟨p, hp, -⟩ := hlim (Classical.arbitrary X)
  have hall : ∀ x₀, Tendsto (fun n => T^[n] x₀) atTop (𝓝 p) := by
    intro x₀
    obtain ⟨p', hp', h⟩ := hlim x₀
    rwa [huniq p p' hp hp']
  have hb : ∀ x₀ n,
      dist (T^[n] x₀) p ≤ q ^ n / (1 - q) * dist x₀ (T x₀) := by
    intro x₀ n
    have h2 : Tendsto (fun k => T^[n + k] x₀) atTop (𝓝 p) := by
      have := (tendsto_add_atTop_iff_nat n).2 (hall x₀)
      simpa only [add_comm] using this
    exact le_of_tendsto (tendsto_const_nhds.dist h2)
      (Eventually.of_forall fun k => later_iterates hq0 hq hT x₀ n k)
  refine ⟨p, hp, fun y hy => huniq y p hy hp, fun x₀ =>
    ⟨hall x₀, hb x₀, fun n => ?_⟩⟩
  have h2 := hb (T^[n] x₀) 1
  rwa [pow_one, Function.iterate_one, ← Function.iterate_succ_apply' T n x₀]
    at h2

/-- The second bound of the theorem is never worse than the first one for the
same iterate: `q/(1 - q) · d(xₙ, xₙ₊₁) ≤ qⁿ⁺¹/(1 - q) · d(x₀, x₁)`. -/
theorem second_bound_better {T : X → X} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y) (x₀ : X) (n : ℕ) :
    q / (1 - q) * dist (T^[n] x₀) (T^[n + 1] x₀) ≤
      q ^ (n + 1) / (1 - q) * dist x₀ (T x₀) := by
  have h1 : 0 ≤ q / (1 - q) := div_nonneg hq0 (by linarith)
  calc q / (1 - q) * dist (T^[n] x₀) (T^[n + 1] x₀)
      ≤ q / (1 - q) * (q ^ n * dist x₀ (T x₀)) :=
        mul_le_mul_of_nonneg_left (neighbours_shrink hq0 hT x₀ n) h1
    _ = q ^ (n + 1) / (1 - q) * dist x₀ (T x₀) := by rw [pow_succ]; ring

/-- **A map of the city, laid on the ground of the city**, shows exactly one
point in its true place: a similarity with the ratio `k ≠ 1` of a complete
space onto itself has exactly one fixed point. (For `k < 1` this is Banach's
theorem, for `k > 1` it is Banach's theorem for the inverse map.) -/
theorem similarity_fixed_point [CompleteSpace X] [Nonempty X] (T : X ≃ X)
    {k : ℝ} (hk0 : 0 < k) (hk : k ≠ 1)
    (hT : ∀ x y, dist (T x) (T y) = k * dist x y) : ∃! p, T p = p := by
  rcases lt_or_gt_of_ne hk with h | h
  · obtain ⟨p, hp, hu, -⟩ := banach hk0.le h fun x y => (hT x y).le
    exact ⟨p, hp, hu⟩
  · have h1 : ∀ x y, dist (T.symm x) (T.symm y) ≤ k⁻¹ * dist x y := by
      intro x y
      have h2 := hT (T.symm x) (T.symm y)
      rw [T.apply_symm_apply, T.apply_symm_apply] at h2
      rw [h2, inv_mul_cancel_left₀ hk0.ne']
    obtain ⟨p, hp, hu, -⟩ :=
      banach (inv_nonneg.2 hk0.le) (inv_lt_one_of_one_lt₀ h) h1
    refine ⟨p, ?_, fun y hy => hu y ?_⟩
    · change T p = p
      conv_lhs => rw [← hp]
      exact T.apply_symm_apply p
    · conv_lhs => rw [← hy]
      exact T.symm_apply_apply y

/-- A plan of the scale `1 : 2`, turned by a right angle and shifted by one
unit, is the map `z ↦ (i/2) z + 1`; it halves all distances, and the one
point in its true place is `4/5 + (2/5) i`. -/
theorem plan_on_the_ground :
    (∀ z w : ℂ, dist (Complex.I / 2 * z + 1) (Complex.I / 2 * w + 1) =
      1 / 2 * dist z w) ∧
    ∀ z : ℂ, Complex.I / 2 * z + 1 = z ↔ z = 4 / 5 + 2 / 5 * Complex.I := by
  constructor
  · intro z w
    rw [Complex.dist_eq, Complex.dist_eq,
      show Complex.I / 2 * z + 1 - (Complex.I / 2 * w + 1) =
        Complex.I / 2 * (z - w) by ring, norm_mul, norm_div,
      Complex.norm_I, Complex.norm_ofNat]
  · intro z
    have hI := Complex.I_mul_I
    constructor
    · intro h
      linear_combination (-(4 / 5) - 2 / 5 * Complex.I) * h +
        (1 / 5 * z) * hI
    · rintro rfl
      linear_combination (1 / 5) * hI

/-- It is enough that some iterate `T^m` shrinks the distances by a factor
`q < 1`: then `T` itself has exactly one fixed point. (If `p` is the fixed
point of `T^m`, then so is `T p`, and so `T p = p`.) -/
theorem iterate_contracts [CompleteSpace X] [Nonempty X] {T : X → X} {m : ℕ}
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hT : ∀ x y, dist (T^[m] x) (T^[m] y) ≤ q * dist x y) :
    ∃! p, T p = p := by
  obtain ⟨p, hp, huniq, -⟩ := banach hq0 hq hT
  refine ⟨p, huniq (T p) ?_, fun y hy => huniq y ?_⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp]
  · exact Function.iterate_fixed hy m

/-- The same on a closed set: if `T` carries a closed set `A ≠ ∅` of a
complete space into itself and shrinks the distances in `A` by `q < 1`, then
`T` has exactly one fixed point in `A`, with the same two bounds. -/
theorem banach_on_closed_set [CompleteSpace X] {A : Set X} (hA : IsClosed A)
    (hne : A.Nonempty) {T : X → X} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hmap : ∀ x ∈ A, T x ∈ A)
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist (T x) (T y) ≤ q * dist x y) :
    ∃ p ∈ A, T p = p ∧ (∀ y ∈ A, T y = y → y = p) ∧
      ∀ x₀ ∈ A, Tendsto (fun n => T^[n] x₀) atTop (𝓝 p) ∧
        (∀ n, dist (T^[n] x₀) p ≤ q ^ n / (1 - q) * dist x₀ (T x₀)) ∧
        ∀ n, dist (T^[n + 1] x₀) p ≤
          q / (1 - q) * dist (T^[n] x₀) (T^[n + 1] x₀) := by
  have hcs : CompleteSpace A := hA.completeSpace_coe
  have hne' : Nonempty A := hne.to_subtype
  let S : A → A := fun x => ⟨T x, hmap x x.2⟩
  have hS : ∀ n (x : A), ((S^[n] x : A) : X) = T^[n] x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  obtain ⟨p, hp, hu, hall⟩ :=
    banach (T := S) hq0 hq fun x y => hT x x.2 y y.2
  refine ⟨p, p.2, congrArg Subtype.val hp, fun y hy hTy =>
    congrArg Subtype.val (hu ⟨y, hy⟩ (Subtype.ext hTy)), fun x₀ hx₀ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall ⟨x₀, hx₀⟩
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · have := (continuous_subtypeVal.tendsto p).comp h1
    exact this.congr fun n => hS n _
  · have := h2 n
    rwa [Subtype.dist_eq, hS] at this
  · have := h3 n
    rwa [Subtype.dist_eq, Subtype.dist_eq, hS, hS] at this

/-- **The test by the derivative**: if `|T'| ≤ q` on `[a, b]`, then
`|T x - T y| ≤ q |x - y|` there, by the mean value theorem. -/
theorem derivative_test {T T' : ℝ → ℝ} {a b q : ℝ}
    (hT : ∀ x ∈ Icc a b, HasDerivWithinAt T (T' x) (Icc a b) x)
    (hq : ∀ x ∈ Icc a b, |T' x| ≤ q) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |T x - T y| ≤ q * |x - y| :=
  fun _ hx _ hy => Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hT hq
    (convex_Icc a b) hy hx

/-- `cos` carries `[0, 1]` into itself and shrinks the distances there by
the factor `q = sin 1`, by the mean value theorem; `0.8414 < q < 0.8415`. -/
theorem cos_contracts :
    (∀ x ∈ Icc (0 : ℝ) 1, Real.cos x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |Real.cos x - Real.cos y| ≤ Real.sin 1 * |x - y|) ∧
    0.8414 < Real.sin 1 ∧ Real.sin 1 < 0.8415 := by
  have hpi := Real.pi_gt_three
  refine ⟨fun x hx => ⟨?_, Real.cos_le_one x⟩, fun x hx y hy => ?_, ?_, ?_⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine derivative_test (T' := fun t => -Real.sin t)
      (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
      (fun t ht => ?_) x hx y hy
    rw [abs_neg, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1])
      (by linarith) ht.2
  · have h := Real.sum_lt_sin_of_pos (x := 1) one_pos (n := 4) (by decide)
      (by decide)
    refine lt_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have h := Real.sin_lt_sum_of_pos (x := 1) one_pos (n := 5) (by decide)
    refine lt_trans h ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- **The fixed point of the cosine**: exactly one number `p` satisfies
`cos p = p`; it is `0.739085…`, and the iterates `0, 1, cos 1, cos (cos 1),
…` converge to it with the error at most `qⁿ/(1 - q)`, `q = sin 1`. -/
theorem cos_fixed_point : ∃ p : ℝ, Real.cos p = p ∧
    (∀ y, Real.cos y = y → y = p) ∧
    0.7390851332 < p ∧ p < 0.7390851333 ∧
    Tendsto (fun n => Real.cos^[n] 0) atTop (𝓝 p) ∧
    ∀ n, |Real.cos^[n] 0 - p| ≤ Real.sin 1 ^ n / (1 - Real.sin 1) := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2, h3, h4⟩ := cos_contracts
  obtain ⟨p, hpA, hp, hu, hall⟩ := banach_on_closed_set
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) (nonempty_Icc.2 zero_le_one)
    (by linarith) (by linarith : Real.sin 1 < 1) h1 h2
  obtain ⟨h5, h6, -⟩ := hall 0 (by norm_num)
  have hlt : ∀ x ∈ Icc (0 : ℝ) 1, (x < Real.cos x → x < p) ∧
      (Real.cos x < x → p < x) := by
    intro x hx
    constructor
    · intro h
      by_contra hc
      have := Real.cos_le_cos_of_nonneg_of_le_pi hpA.1 (by linarith [hx.2])
        (not_lt.1 hc)
      linarith [not_lt.1 hc]
    · intro h
      by_contra hc
      have := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hpA.2])
        (not_lt.1 hc)
      linarith [not_lt.1 hc]
  refine ⟨p, hp, fun y hy => ?_, ?_, ?_, h5, fun n => ?_⟩
  · -- every solution lies in `[0, 1]`
    have hy1 : y ≤ 1 := hy ▸ Real.cos_le_one y
    have hy2 : -1 ≤ y := hy ▸ Real.neg_one_le_cos y
    have hy0 : 0 < Real.cos y :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact hu y ⟨by linarith, hy1⟩ hy
  · refine (hlt 0.7390851332 (by norm_num)).1 ?_
    have h := Real.sum_lt_cos (x := 0.7390851332) (by norm_num) (n := 8)
      (by decide) (by decide)
    refine lt_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (hlt 0.7390851333 (by norm_num)).2 ?_
    have h := Real.cos_lt_sum (x := 0.7390851333) (by norm_num) (n := 7)
      (by decide) (by decide)
    refine lt_trans h ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have := h6 n
    simpa [Real.dist_eq] using this

/-! The iterates of the cosine to ten decimals, with a verified error. -/

/-- The iterates `cos (cos (… cos 0))` times `10¹⁰`, rounded. -/
private def cosDigits : List ℕ :=
  [0, 10000000000, 5403023059, 8575532158, 6542897905, 7934803587,
    7013687736, 7639596829, 7221024250, 7504177618, 7314040424,
    7442373549, 7356047404, 7414250866, 7375068905, 7401473356,
    7383692041, 7395672022, 7387603199, 7393038924, 7389377567,
    7391843998, 7390182624, 7391301765, 7390547907, 7391055719,
    7390713653, 7390944074, 7390788860, 7390893414, 7390822985,
    7390870427, 7390838470, 7390859996, 7390845496, 7390855264,
    7390848684, 7390853116, 7390850130, 7390852142, 7390850787,
    7390851699]

/-- The partial sum with `k` terms of the series of the cosine, over `ℚ`. -/
private def cosSum (k : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range k, (-1) ^ i * x ^ (2 * i) / (2 * i).factorial

private theorem cosSum_cast (k : ℕ) (x : ℚ) : ((cosSum k x : ℚ) : ℝ) =
    ∑ i ∈ Finset.range k, (-1) ^ i * (x : ℝ) ^ (2 * i) /
      ((2 * i).factorial : ℝ) := by
  simp [cosSum]

/-- One step of the table, checked with exact fractions. -/
private theorem cos_digits_step : ∀ n < 41,
    cosSum 7 (((cosDigits.getD n 0 - 5 : ℕ) : ℚ) / 10 ^ 10) ≤
      ((cosDigits.getD (n + 1) 0 : ℚ) + 5) / 10 ^ 10 ∧
    ((cosDigits.getD (n + 1) 0 : ℚ) - 5) / 10 ^ 10 ≤
      cosSum 8 (((cosDigits.getD n 0 + 5 : ℕ) : ℚ) / 10 ^ 10) ∧
    cosDigits.getD n 0 ≤ 10 ^ 10 := by
  decide +kernel

private theorem iterate_nonneg (n : ℕ) : 0 ≤ Real.cos^[n + 1] 0 := by
  have hpi := Real.pi_gt_three
  have h : ∀ n, Real.cos^[n] 0 ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact cos_contracts.1 _ ih
  exact (h _).1

/-- Every iterate up to `n = 41` is known with an error of `5 · 10⁻¹⁰`. -/
private theorem cos_digits (n : ℕ) (hn : n ≤ 41) :
    |Real.cos^[n] 0 - (cosDigits.getD n 0 : ℝ) / 10 ^ 10| ≤ 5 / 10 ^ 10 := by
  have hpi := Real.pi_gt_three
  induction n with
  | zero => norm_num [cosDigits]
  | succ n ih =>
    have h1 := abs_le.1 (ih (by lia))
    obtain ⟨h2, h3, h4⟩ := cos_digits_step n (by lia)
    set m := cosDigits.getD n 0
    set m' := cosDigits.getD (n + 1) 0
    set x := Real.cos^[n] 0 with hx
    set aq : ℚ := ((m - 5 : ℕ) : ℚ) / 10 ^ 10 with ha
    set bq : ℚ := ((m + 5 : ℕ) : ℚ) / 10 ^ 10 with hb
    have h2' : ((cosSum 7 aq : ℚ) : ℝ) ≤ ((m' : ℝ) + 5) / 10 ^ 10 := by
      have := (Rat.cast_le (K := ℝ)).2 h2
      push_cast at this; exact this
    have h3' : ((m' : ℝ) - 5) / 10 ^ 10 ≤ ((cosSum 8 bq : ℚ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this; exact this
    rw [cosSum_cast] at h2' h3'
    have h4' : (m : ℝ) ≤ 10 ^ 10 := by exact_mod_cast h4
    have hx0 : 0 ≤ x := by
      rcases n with _ | n
      · simp [hx]
      · exact iterate_nonneg n
    -- the two ends of the interval that contains `x`
    have hb' : (bq : ℝ) = (m + 5) / 10 ^ 10 := by rw [hb]; push_cast; ring
    have hax : (aq : ℝ) ≤ x := by
      rcases le_total 5 m with h | h
      · have : (aq : ℝ) = (m - 5) / 10 ^ 10 := by
          rw [ha]; push_cast [Nat.cast_sub h]; ring
        rw [this]; linarith [h1.1, sub_div (m : ℝ) 5 (10 ^ 10)]
      · have : (aq : ℝ) = 0 := by rw [ha, Nat.sub_eq_zero_of_le h]; simp
        rw [this]; exact hx0
    have ha0 : (0 : ℝ) ≤ aq := by rw [ha]; positivity
    have hxb : x ≤ bq := by
      rw [hb']; linarith [h1.2, add_div (m : ℝ) 5 (10 ^ 10)]
    have hb1 : (bq : ℝ) ≤ 2 := by
      rw [hb', div_le_iff₀ (by norm_num)]; linarith
    have hb0 : (bq : ℝ) ≠ 0 := by rw [hb']; positivity
    have c1 := Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) hax
    have c2 := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hxb
    have c3 := Real.cos_le_sum (aq : ℝ) (n := 7) (by decide)
    have c4 := Real.sum_lt_cos hb0 (n := 8) (by decide) (by decide)
    rw [Function.iterate_succ_apply', ← hx, abs_le]
    rw [add_div] at h2'
    rw [sub_div] at h3'
    constructor <;> linarith

/-- The iterates of the cosine from `x₀ = 0`: `1`, `0.540302`, `0.857553`,
`0.654290`, `0.793480`, …, `x₁₀ = 0.731404`, `x₂₀ = 0.738938`. -/
theorem cos_table : Real.cos^[1] 0 = 1 ∧
    |Real.cos^[2] 0 - 0.540302| < 0.0000005 ∧
    |Real.cos^[3] 0 - 0.857553| < 0.0000005 ∧
    |Real.cos^[4] 0 - 0.654290| < 0.0000005 ∧
    |Real.cos^[5] 0 - 0.793480| < 0.0000005 ∧
    |Real.cos^[10] 0 - 0.731404| < 0.0000005 ∧
    |Real.cos^[20] 0 - 0.738938| < 0.0000005 := by
  have h2 := abs_le.1 (cos_digits 2 (by norm_num))
  have h3 := abs_le.1 (cos_digits 3 (by norm_num))
  have h4 := abs_le.1 (cos_digits 4 (by norm_num))
  have h5 := abs_le.1 (cos_digits 5 (by norm_num))
  have h10 := abs_le.1 (cos_digits 10 (by norm_num))
  have h20 := abs_le.1 (cos_digits 20 (by norm_num))
  simp only [cosDigits, List.getD_cons_succ, List.getD_cons_zero] at *
  push_cast at *
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;>
    constructor <;> linarith

/-- Every step makes the error smaller, at least by the factor `sin 1`. -/
theorem cos_errors_shrink (p : ℝ) (hp : Real.cos p = p) (n : ℕ) :
    |Real.cos^[n + 1] 0 - p| ≤ Real.sin 1 * |Real.cos^[n] 0 - p| := by
  obtain ⟨p', -, hu, h1, h2, -⟩ := cos_fixed_point
  obtain rfl := hu p hp
  have h3 : Real.cos^[n] 0 ∈ Icc (0 : ℝ) 1 := by
    rcases n with _ | n
    · simp
    · refine ⟨iterate_nonneg n, ?_⟩
      rw [Function.iterate_succ_apply']; exact Real.cos_le_one _
  have h4 := cos_contracts.2.1 _ h3 p ⟨by linarith, by linarith⟩
  rwa [hp, ← Function.iterate_succ_apply' Real.cos n 0] at h4

/-- **How many steps for six decimals?** With `q = sin 1` the first bound
falls below `5 · 10⁻⁷` at `n = 95` and not before; the second bound, which
compares neighbours, at `n = 41`; the error itself at `n = 35`. -/
theorem cos_steps (p : ℝ) (hp : Real.cos p = p) :
    (Real.sin 1 ^ 95 / (1 - Real.sin 1) < 0.0000005 ∧
      0.0000005 < Real.sin 1 ^ 94 / (1 - Real.sin 1)) ∧
    (Real.sin 1 / (1 - Real.sin 1) *
        |Real.cos^[40] 0 - Real.cos^[41] 0| < 0.0000005 ∧
      0.0000005 < Real.sin 1 / (1 - Real.sin 1) *
        |Real.cos^[39] 0 - Real.cos^[40] 0|) ∧
    |Real.cos^[35] 0 - p| < 0.0000005 ∧
    0.0000005 < |Real.cos^[34] 0 - p| := by
  obtain ⟨p', -, hu, h1, h2, -⟩ := cos_fixed_point
  obtain rfl := hu p hp
  have q1 : 0.84147 < Real.sin 1 := by
    have h := Real.sum_lt_sin_of_pos (x := 1) one_pos (n := 6) (by decide)
      (by decide)
    refine lt_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have q2 : Real.sin 1 < 0.84148 := by
    have h := Real.sin_lt_sum_of_pos (x := 1) one_pos (n := 5) (by decide)
    refine lt_trans h ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  set q := Real.sin 1
  have h0 : 0 < 1 - q := by linarith
  have h34 := abs_le.1 (cos_digits 34 (by norm_num))
  have h35 := abs_le.1 (cos_digits 35 (by norm_num))
  have h39 := abs_le.1 (cos_digits 39 (by norm_num))
  have h40 := abs_le.1 (cos_digits 40 (by norm_num))
  have h41 := abs_le.1 (cos_digits 41 (by norm_num))
  simp only [cosDigits, List.getD_cons_succ, List.getD_cons_zero] at *
  push_cast at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_lt_iff₀ h0]
    calc q ^ 95 ≤ 0.84148 ^ 95 := by gcongr
      _ < 0.0000005 * (1 - 0.84148) := by norm_num
      _ ≤ _ := by gcongr
  · rw [lt_div_iff₀ h0]
    calc 0.0000005 * (1 - q) ≤ 0.0000005 * (1 - 0.84147) := by gcongr
      _ < 0.84147 ^ 94 := by norm_num
      _ ≤ _ := by gcongr
  · have h3 : |Real.cos^[40] 0 - Real.cos^[41] 0| ≤ 0.0000000922 := by
      rw [abs_le]; constructor <;> linarith
    have h4 : q / (1 - q) ≤ 5.31 := by
      rw [div_le_iff₀ h0]; linarith
    exact lt_of_le_of_lt (mul_le_mul h4 h3 (abs_nonneg _) (by norm_num))
      (by norm_num)
  · have h3 : 0.000000134 ≤ |Real.cos^[39] 0 - Real.cos^[40] 0| := by
      rw [le_abs]; left; linarith
    have h4 : 5.3 ≤ q / (1 - q) := by
      rw [le_div_iff₀ h0]; linarith
    calc (0.0000005 : ℝ) < 5.3 * 0.000000134 := by norm_num
      _ ≤ _ := by gcongr
  · rw [abs_lt]; constructor <;> linarith
  · rw [lt_abs]; right; linarith

/-- **The derivative at the fixed point is the factor of one step**: if the
iterates of `T` tend to the fixed point `p`, without reaching it, then the
ratio `(xₙ₊₁ - p)/(xₙ - p)` of two neighbouring errors tends to `T'(p)`. -/
theorem rate_is_derivative {T : ℝ → ℝ} {p m x₀ : ℝ} (hT : HasDerivAt T m p)
    (hp : T p = p) (h : Tendsto (fun n => T^[n] x₀) atTop (𝓝 p))
    (hne : ∀ n, T^[n] x₀ ≠ p) :
    Tendsto (fun n => (T^[n + 1] x₀ - p) / (T^[n] x₀ - p)) atTop (𝓝 m) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hT).comp
    (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hne⟩)
  refine h1.congr fun n => ?_
  rw [Function.comp_apply, slope_def_field, hp, Function.iterate_succ_apply']

/-- For the cosine the factor of one step tends to `-sin p = -0.6736…`: the
errors change their sign and shrink by about a third. -/
theorem cos_rate (p : ℝ) (hp : Real.cos p = p) :
    Tendsto (fun n => (Real.cos^[n + 1] 0 - p) / (Real.cos^[n] 0 - p)) atTop
      (𝓝 (-Real.sin p)) ∧ 0.6736 < Real.sin p ∧ Real.sin p < 0.6737 := by
  have hpi := Real.pi_gt_three
  obtain ⟨p', -, hu, h1, h2, h3, -⟩ := cos_fixed_point
  obtain rfl := hu p hp
  refine ⟨rate_is_derivative (Real.hasDerivAt_cos p) hp h3 fun n => ?_, ?_⟩
  · induction n with
    | zero => simp only [Function.iterate_zero, id_eq]; linarith
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      refine ih (Real.injOn_cos ⟨?_, ?_⟩ ⟨by linarith, by linarith⟩
        (h.trans hp.symm))
      · rcases n with _ | n
        · simp
        · exact iterate_nonneg n
      · rcases n with _ | n
        · simp; linarith
        · rw [Function.iterate_succ_apply']
          linarith [Real.cos_le_one (Real.cos^[n] 0)]
  · have h4 := Real.sin_sq_add_cos_sq p
    have h5 : 0 < Real.sin p :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hp] at h4
    constructor <;> nlinarith

/-- **Heron's step** `h(x) = (x + c/x)/2` has the fixed point `√c`, and its
derivative there is `0`: the factor of one step tends to `0`. -/
theorem heron_flat {c : ℝ} (hc : 0 < c) :
    (√c + c / √c) / 2 = √c ∧
    HasDerivAt (fun x : ℝ => (x + c / x) / 2) 0 (√c) := by
  have h0 := Real.sqrt_pos.2 hc
  have h1 : c / √c = √c := Real.div_sqrt
  refine ⟨by rw [h1]; ring, ?_⟩
  have h2 := ((hasDerivAt_id (√c)).add
    ((hasDerivAt_inv h0.ne').const_mul c)).div_const 2
  have h3 : (1 + c * -(√c ^ 2)⁻¹) / 2 = 0 := by
    rw [Real.sq_sqrt hc.le]; field_simp; ring
  rw [h3] at h2
  exact h2.congr_of_eventuallyEq (.of_forall fun x => by
    simp [div_eq_mul_inv])

/-- Completeness is needed: `x ↦ x/2` carries `(0, 1]` into itself and
halves all distances, and it has no fixed point there. -/
theorem half_no_fixed_point :
    (∀ x ∈ Ioc (0 : ℝ) 1, x / 2 ∈ Ioc (0 : ℝ) 1) ∧
    (∀ x y : ℝ, |x / 2 - y / 2| = 1 / 2 * |x - y|) ∧
    ∀ x ∈ Ioc (0 : ℝ) 1, x / 2 ≠ x := by
  refine ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩,
    fun x y => ?_, fun x hx h => ?_⟩
  · rw [← sub_div, abs_div, abs_two]; ring
  · linarith [hx.1]

/-- One factor `q < 1` for all pairs is needed: `x ↦ x + 1/x` carries the
closed set `[1, ∞)` into itself and shrinks every distance in it,
`|T x - T y| < |x - y|`, and it has no fixed point. So by Banach's theorem
there is no number `q < 1` with `|T x - T y| ≤ q |x - y|` for all pairs. -/
theorem shrinking_is_not_enough :
    (∀ x ∈ Ici (1 : ℝ), x + 1 / x ∈ Ici (1 : ℝ)) ∧
    (∀ x ∈ Ici (1 : ℝ), ∀ y ∈ Ici (1 : ℝ), x ≠ y →
      |(x + 1 / x) - (y + 1 / y)| < |x - y|) ∧
    (∀ x ∈ Ici (1 : ℝ), x + 1 / x ≠ x) ∧
    ¬ ∃ q < 1, ∀ x ∈ Ici (1 : ℝ), ∀ y ∈ Ici (1 : ℝ),
      |(x + 1 / x) - (y + 1 / y)| ≤ q * |x - y| := by
  have hpos : ∀ x ∈ Ici (1 : ℝ), 0 < x := fun x hx =>
    lt_of_lt_of_le one_pos hx
  have hmap : ∀ x ∈ Ici (1 : ℝ), x + 1 / x ∈ Ici (1 : ℝ) := fun x hx => by
    have : 0 < 1 / x := one_div_pos.2 (hpos x hx)
    exact (mem_Ici.1 hx).trans (by linarith)
  have hne : ∀ x ∈ Ici (1 : ℝ), x + 1 / x ≠ x := fun x hx h => by
    have : 0 < 1 / x := one_div_pos.2 (hpos x hx)
    linarith
  refine ⟨hmap, fun x hx y hy hxy => ?_, hne, ?_⟩
  · have h1 := hpos x hx
    have h2 := hpos y hy
    have h3 : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx hy
    have e : (x + 1 / x) - (y + 1 / y) = (x - y) * (1 - 1 / (x * y)) := by
      field_simp; ring
    have h4 : 0 < 1 / (x * y) := by positivity
    have h5 : 1 / (x * y) ≤ 1 := by rw [div_le_one (by positivity)]; exact h3
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 1 / (x * y))]
    have h6 : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
    nlinarith
  · rintro ⟨q, hq, h⟩
    obtain ⟨p, hp, h1, -⟩ := banach_on_closed_set isClosed_Ici
      ⟨1, mem_Ici.2 le_rfl⟩ (le_max_right q 0) (max_lt hq one_pos) hmap
      fun x hx y hy => (h x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left q 0) (abs_nonneg _))
    exact hne p hp h1

/-! ## Differential equations: the theorem of Picard and Lindelöf -/

section Picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- **A differential equation is a fixed point.** Let `f` be continuous on
`[c, d] × U` and `x₀ ∈ [c, d]`. A continuous `y : [c, d] → U` satisfies
`y' = f(x, y)`, `y(x₀) = y₀` exactly when `y = P y`, where
`(P y)(x) = y₀ + ∫ f(t, y(t)) dt`, from `x₀` to `x`. -/
theorem integral_equation {f : ℝ → E → E} {c d x₀ : ℝ} {y₀ : E} {U : Set E}
    (hx₀ : x₀ ∈ Icc c d)
    (hf : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc c d ×ˢ U))
    {y : ℝ → E} (hy : ContinuousOn y (Icc c d))
    (hU : ∀ x ∈ Icc c d, y x ∈ U) :
    (y x₀ = y₀ ∧
      ∀ x ∈ Icc c d, HasDerivWithinAt y (f x (y x)) (Icc c d) x) ↔
    ∀ x ∈ Icc c d, y x = y₀ + ∫ t in x₀..x, f t (y t) := by
  constructor
  · rintro ⟨h1, h2⟩ x hx
    have hs : uIcc x₀ x ⊆ Icc c d := uIcc_subset_Icc hx₀ hx
    have h3 := ODE.picard_eq_of_hasDerivAt (f := f) (α := y) (u := U)
      (t₀ := x₀) (t := x) (hf.mono (prod_mono_left hs))
      (fun t ht => (h2 t (hs ht)).mono hs) (fun t ht => hU t (hs ht))
    rw [← h3, h1, ODE.picard_apply]
  · intro h
    refine ⟨by simpa using h x₀ hx₀, fun x hx => ?_⟩
    exact (ODE.hasDerivWithinAt_picard_Icc hx₀ hf hy hU y₀ hx).congr_of_mem h
      hx

omit [CompleteSpace E] in
/-- **The two estimates of the proof.** On the box `|x - x₀| ≤ a`,
`‖y - y₀‖ ≤ b` let `f` be continuous with `‖f‖ ≤ M` and
`‖f(x, y) - f(x, z)‖ ≤ L ‖y - z‖`, and let `h ≤ a`, `M h ≤ b`. For functions
`u`, `v` on `[x₀ - h, x₀ + h]` with values in the ball, `P u` has values in
the ball, and `P u`, `P v` differ by at most `L h` times the largest
difference `D` of `u` and `v`. -/
theorem picard_estimates {f : ℝ → E → E} {x₀ : ℝ} {y₀ : E}
    {a b M L h D : ℝ}
    (hf : ContinuousOn (fun p : ℝ × E => f p.1 p.2)
      (Icc (x₀ - a) (x₀ + a) ×ˢ closedBall y₀ b))
    (hM : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b, ‖f x y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b,
      ∀ z ∈ closedBall y₀ b, ‖f x y - f x z‖ ≤ L * ‖y - z‖)
    (ha : h ≤ a) (hb : M * h ≤ b) {u v : ℝ → E}
    (hu : ContinuousOn u (Icc (x₀ - h) (x₀ + h)))
    (hv : ContinuousOn v (Icc (x₀ - h) (x₀ + h)))
    (hub : ∀ x ∈ Icc (x₀ - h) (x₀ + h), u x ∈ closedBall y₀ b)
    (hvb : ∀ x ∈ Icc (x₀ - h) (x₀ + h), v x ∈ closedBall y₀ b)
    (hD : ∀ x ∈ Icc (x₀ - h) (x₀ + h), ‖u x - v x‖ ≤ D) :
    ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      y₀ + (∫ t in x₀..x, f t (u t)) ∈ closedBall y₀ b ∧
      ‖(y₀ + ∫ t in x₀..x, f t (u t)) - (y₀ + ∫ t in x₀..x, f t (v t))‖ ≤
        L * h * D := by
  intro x hx
  have h0 : 0 ≤ h := by linarith [hx.1, hx.2]
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hs : uIcc x₀ x ⊆ Icc (x₀ - h) (x₀ + h) := uIcc_subset_Icc hx₀ hx
  have hs' : Icc (x₀ - h) (x₀ + h) ⊆ Icc (x₀ - a) (x₀ + a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hs'' : ∀ t ∈ uIoc x₀ x, t ∈ Icc (x₀ - h) (x₀ + h) := fun t ht =>
    hs (uIoc_subset_uIcc ht)
  have habs : |x - x₀| ≤ h := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM x₀ (hs' hx₀) (u x₀) (hub x₀ hx₀))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x₀ hx₀)
  have hi : ∀ w : ℝ → E, ContinuousOn w (Icc (x₀ - h) (x₀ + h)) →
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), w x ∈ closedBall y₀ b) →
      IntervalIntegrable (fun t => f t (w t)) MeasureTheory.volume x₀ x := by
    intro w hw hwb
    refine ContinuousOn.intervalIntegrable ?_
    exact (hf.comp (continuousOn_id.prodMk hw) fun t ht =>
      ⟨hs' ht, hwb t ht⟩).mono hs
  constructor
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    calc _ ≤ M * |x - x₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
            hM t (hs' (hs'' t ht)) _ (hub t (hs'' t ht))
      _ ≤ M * h := by gcongr
      _ ≤ b := hb
  · rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hi u hu hub) (hi v hv hvb)]
    calc _ ≤ L * D * |x - x₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
          intro t ht
          have ht' := hs'' t ht
          exact (hL t (hs' ht') _ (hub t ht') _ (hvb t ht')).trans
            (mul_le_mul_of_nonneg_left (hD t ht') hL0)
      _ ≤ L * D * h := by gcongr
      _ = L * h * D := by ring

/-- **The theorem of Picard and Lindelöf.** Let `f` be continuous on the box
`|x - x₀| ≤ a`, `‖y - y₀‖ ≤ b`, let `‖f‖ ≤ M` there, and let the Lipschitz
condition `‖f(x, y) - f(x, z)‖ ≤ L ‖y - z‖` hold. If `0 < h ≤ a` and
`M h ≤ b`, then the problem `y' = f(x, y)`, `y(x₀) = y₀` has exactly one
solution on `[x₀ - h, x₀ + h]` with values in the ball. (The values `y` lie
in `ℝⁿ` or in any complete normed space.) -/
theorem picard_lindelof {f : ℝ → E → E} {x₀ : ℝ} {y₀ : E} {a b M L h : ℝ}
    (hf : ContinuousOn (fun p : ℝ × E => f p.1 p.2)
      (Icc (x₀ - a) (x₀ + a) ×ˢ closedBall y₀ b))
    (hM : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b, ‖f x y‖ ≤ M)
    (hL : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b,
      ∀ z ∈ closedBall y₀ b, ‖f x y - f x z‖ ≤ L * ‖y - z‖)
    (hb0 : 0 < b) (h0 : 0 < h) (ha : h ≤ a) (hb : M * h ≤ b) :
    ∃ y : ℝ → E, (y x₀ = y₀ ∧ ∀ x ∈ Icc (x₀ - h) (x₀ + h),
        y x ∈ closedBall y₀ b ∧
        HasDerivWithinAt y (f x (y x)) (Icc (x₀ - h) (x₀ + h)) x) ∧
      ∀ z : ℝ → E, (z x₀ = y₀ ∧ ∀ x ∈ Icc (x₀ - h) (x₀ + h),
        z x ∈ closedBall y₀ b ∧
        HasDerivWithinAt z (f x (z x)) (Icc (x₀ - h) (x₀ + h)) x) →
      ∀ x ∈ Icc (x₀ - h) (x₀ + h), z x = y x := by
  have hs : Icc (x₀ - h) (x₀ + h) ⊆ Icc (x₀ - a) (x₀ + a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM x₀ (hs hx₀) y₀ (mem_closedBall_self hb0.le))
  -- the hypotheses in the form of Mathlib
  have hlip : ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      LipschitzOnWith L.toNNReal (f x) (closedBall y₀ b) := by
    intro x hx
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (hL x (hs hx) y hy z hz).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  have hPL : IsPicardLindelof f (tmin := x₀ - h) (tmax := x₀ + h) ⟨x₀, hx₀⟩
      y₀ (.mk b hb0.le) 0 (.mk M hM0) L.toNNReal := by
    refine ⟨hlip, fun y hy => ?_, fun x hx y hy => hM x (hs hx) y hy, ?_⟩
    · exact hf.comp (f := fun x : ℝ => (x, y)) (by fun_prop)
        fun x hx => ⟨hs hx, hy⟩
    · simpa using hb
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL
    (mem_closedBall_self le_rfl)
  have h1 : ∀ x ∈ Icc (x₀ - h) (x₀ + h), α.compProj x ∈ closedBall y₀ b :=
    fun x _ => α.compProj_mem_closedBall hPL.mul_max_le
  have h2 : ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      α.compProj x = ODE.picard f x₀ y₀ α.compProj x := by
    intro x hx
    rw [ODE.FunSpace.compProj_of_mem hx]
    conv_lhs => rw [← hα]
    rfl
  have h3 := (integral_equation (f := f) (y₀ := y₀) (y := α.compProj) hx₀
    (hf.mono (prod_mono_left hs)) α.continuous_compProj.continuousOn h1).2 h2
  refine ⟨α.compProj, ⟨h3.1, fun x hx => ⟨h1 x hx, h3.2 x hx⟩⟩, ?_⟩
  rintro z ⟨hz0, hz⟩
  have hnhds : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), Icc (x₀ - h) (x₀ + h) ∈ 𝓝 t :=
    fun t ht => Icc_mem_nhds ht.1 ht.2
  exact ODE_solution_unique_of_mem_Icc (v := f)
    (s := fun _ => closedBall y₀ b) (K := L.toNNReal) (t₀ := x₀)
    (fun t ht => hlip t (Ioo_subset_Icc_self ht)) ⟨by linarith, by linarith⟩
    (fun t ht => (hz t ht).2.continuousWithinAt)
    (fun t ht => (hz t (Ioo_subset_Icc_self ht)).2.hasDerivAt (hnhds t ht))
    (fun t ht => (hz t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (h3.2 t ht).continuousWithinAt)
    (fun t ht => (h3.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (hnhds t ht))
    (fun t ht => h1 t (Ioo_subset_Icc_self ht)) (hz0.trans h3.1.symm)

/-- **Picard's iterations** of the problem `y' = f(x, y)`, `y(x₀) = y₀`: the
start is the constant `u₀ = y₀`, and `uₙ₊₁(x) = y₀ + ∫ f(t, uₙ(t)) dt`, from
`x₀` to `x`. -/
noncomputable def picardIter (f : ℝ → E → E) (x₀ : ℝ) (y₀ : E) :
    ℕ → ℝ → E
  | 0 => fun _ => y₀
  | n + 1 => fun x => y₀ + ∫ t in x₀..x, f t (picardIter f x₀ y₀ n t)

omit [CompleteSpace E] in
/-- The integral of a continuous function depends continuously on its upper
bound. -/
private lemma primitive_continuous {g : ℝ → E} {c d x₀ : ℝ}
    (hg : ContinuousOn g (Icc c d)) (hx₀ : x₀ ∈ Icc c d) :
    ContinuousOn (fun x => ∫ t in x₀..x, g t) (Icc c d) := by
  have hu := uIcc_of_le (hx₀.1.trans hx₀.2)
  rw [← hu] at hg hx₀ ⊢
  exact intervalIntegral.continuousOn_primitive_interval'
    hg.intervalIntegrable hx₀

omit [CompleteSpace E] in
/-- One integration raises the exponent by one and divides by it. -/
private lemma integral_step {g₁ g₂ : ℝ → E} {y₀ : E} {x₀ x L D : ℝ} {n : ℕ}
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (h1 : IntervalIntegrable g₁ MeasureTheory.volume x₀ x)
    (h2 : IntervalIntegrable g₂ MeasureTheory.volume x₀ x)
    (h : ∀ t ∈ uIoc x₀ x,
      ‖g₁ t - g₂ t‖ ≤ L * ((L * |t - x₀|) ^ n / n.factorial * D)) :
    ‖(y₀ + ∫ t in x₀..x, g₁ t) - (y₀ + ∫ t in x₀..x, g₂ t)‖ ≤
      (L * |x - x₀|) ^ (n + 1) / (n + 1).factorial * D := by
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h2]
  have h3 : ‖∫ t in x₀..x, (g₁ t - g₂ t)‖ ≤
      |∫ t in x₀..x, L * ((L * |t - x₀|) ^ n / n.factorial * D)| :=
    intervalIntegral.norm_integral_le_abs_of_norm_le
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2
        (.of_forall h)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h4 : ∀ t : ℝ, L * ((L * |t - x₀|) ^ n / n.factorial * D) =
      L ^ (n + 1) / n.factorial * D * |t - x₀| ^ n := fun t => by
    rw [mul_pow]; ring
  refine h3.trans (le_of_eq ?_)
  simp only [h4]
  rw [intervalIntegral.integral_const_mul, abs_mul,
    intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    integral_pow_abs_sub_uIoc, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

omit [CompleteSpace E] in
/-- **After `n` integrations the factor is `(L |x - x₀|)ⁿ/n!`.** Two sequences
of functions made by the same rule `uₙ₊₁ = P uₙ`, `vₙ₊₁ = P vₙ` from starts
with values in the ball that differ by at most `D`. (The hypotheses are those
of the theorem.) The factor tends to `0`, however long the interval is. -/
theorem picard_iterates {f : ℝ → E → E} {x₀ : ℝ} {y₀ : E}
    {a b M L h D : ℝ}
    (hf : ContinuousOn (fun p : ℝ × E => f p.1 p.2)
      (Icc (x₀ - a) (x₀ + a) ×ˢ closedBall y₀ b))
    (hM : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b, ‖f x y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b,
      ∀ z ∈ closedBall y₀ b, ‖f x y - f x z‖ ≤ L * ‖y - z‖)
    (ha : h ≤ a) (hb : M * h ≤ b) {u v : ℕ → ℝ → E}
    (hu : ContinuousOn (u 0) (Icc (x₀ - h) (x₀ + h)))
    (hv : ContinuousOn (v 0) (Icc (x₀ - h) (x₀ + h)))
    (hub : ∀ x ∈ Icc (x₀ - h) (x₀ + h), u 0 x ∈ closedBall y₀ b)
    (hvb : ∀ x ∈ Icc (x₀ - h) (x₀ + h), v 0 x ∈ closedBall y₀ b)
    (hu' : ∀ n, ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      u (n + 1) x = y₀ + ∫ t in x₀..x, f t (u n t))
    (hv' : ∀ n, ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      v (n + 1) x = y₀ + ∫ t in x₀..x, f t (v n t))
    (hD : ∀ x ∈ Icc (x₀ - h) (x₀ + h), ‖u 0 x - v 0 x‖ ≤ D) (n : ℕ) :
    ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      ‖u n x - v n x‖ ≤ (L * |x - x₀|) ^ n / n.factorial * D := by
  intro x hx
  have h0 : 0 ≤ h := by linarith [hx.1, hx.2]
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hs' : Icc (x₀ - h) (x₀ + h) ⊆ Icc (x₀ - a) (x₀ + a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  -- the integrand along a continuous function with values in the ball
  have hc : ∀ w : ℝ → E, ContinuousOn w (Icc (x₀ - h) (x₀ + h)) →
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), w x ∈ closedBall y₀ b) →
      ContinuousOn (fun t => f t (w t)) (Icc (x₀ - h) (x₀ + h)) :=
    fun w hw hwb => hf.comp (continuousOn_id.prodMk hw) fun t ht =>
      ⟨hs' ht, hwb t ht⟩
  -- all iterates are continuous and stay in the ball
  have key : ∀ w : ℕ → ℝ → E, ContinuousOn (w 0) (Icc (x₀ - h) (x₀ + h)) →
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), w 0 x ∈ closedBall y₀ b) →
      (∀ n, ∀ x ∈ Icc (x₀ - h) (x₀ + h),
        w (n + 1) x = y₀ + ∫ t in x₀..x, f t (w n t)) → ∀ n,
      ContinuousOn (w n) (Icc (x₀ - h) (x₀ + h)) ∧
        ∀ x ∈ Icc (x₀ - h) (x₀ + h), w n x ∈ closedBall y₀ b := by
    intro w hw hwb hw' n
    induction n with
    | zero => exact ⟨hw, hwb⟩
    | succ n ih =>
      constructor
      · exact (continuousOn_const.add (primitive_continuous
          (hc _ ih.1 ih.2) hx₀)).congr fun x hx => hw' n x hx
      · intro x hx
        rw [hw' n x hx]
        exact (picard_estimates (D := 0) hf hM hL0 hL ha hb ih.1 ih.1 ih.2
          ih.2 (fun x _ => by simp) x hx).1
  induction n generalizing x with
  | zero => simpa using hD x hx
  | succ n ih =>
    have hs : uIcc x₀ x ⊆ Icc (x₀ - h) (x₀ + h) := uIcc_subset_Icc hx₀ hx
    have hi : ∀ w : ℕ → ℝ → E, ContinuousOn (w 0) (Icc (x₀ - h) (x₀ + h)) →
        (∀ x ∈ Icc (x₀ - h) (x₀ + h), w 0 x ∈ closedBall y₀ b) →
        (∀ n, ∀ x ∈ Icc (x₀ - h) (x₀ + h),
          w (n + 1) x = y₀ + ∫ t in x₀..x, f t (w n t)) →
        IntervalIntegrable (fun t => f t (w n t)) MeasureTheory.volume x₀ x :=
      fun w h1 h2 h3 => ((hc _ (key w h1 h2 h3 n).1
        (key w h1 h2 h3 n).2).mono hs).intervalIntegrable
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x₀ hx₀)
    rw [hu' n x hx, hv' n x hx]
    refine integral_step hL0 hD0 (hi u hu hub hu') (hi v hv hvb hv')
      fun t ht => ?_
    have ht' := hs (uIoc_subset_uIcc ht)
    exact (hL t (hs' ht') _ ((key u hu hub hu' n).2 t ht') _
      ((key v hv hvb hv' n).2 t ht')).trans
      (mul_le_mul_of_nonneg_left (ih t ht') hL0)

/-- **The error of Picard's iterations**: if `y` is the solution on
`[x₀ - h, x₀ + h]` with values in the ball, then
`‖uₙ(x) - y(x)‖ ≤ (L |x - x₀|)ⁿ/n! · b`. So they converge to it, and at the
same pace on the whole interval. -/
theorem picard_error {f : ℝ → E → E} {x₀ : ℝ} {y₀ : E} {a b M L h : ℝ}
    (hf : ContinuousOn (fun p : ℝ × E => f p.1 p.2)
      (Icc (x₀ - a) (x₀ + a) ×ˢ closedBall y₀ b))
    (hM : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b, ‖f x y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ closedBall y₀ b,
      ∀ z ∈ closedBall y₀ b, ‖f x y - f x z‖ ≤ L * ‖y - z‖)
    (hb0 : 0 ≤ b) (h0 : 0 ≤ h) (ha : h ≤ a) (hb : M * h ≤ b) {y : ℝ → E}
    (hy : y x₀ = y₀ ∧ ∀ x ∈ Icc (x₀ - h) (x₀ + h), y x ∈ closedBall y₀ b ∧
      HasDerivWithinAt y (f x (y x)) (Icc (x₀ - h) (x₀ + h)) x) (n : ℕ) :
    ∀ x ∈ Icc (x₀ - h) (x₀ + h), ‖picardIter f x₀ y₀ n x - y x‖ ≤
      (L * |x - x₀|) ^ n / n.factorial * b := by
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have hs : Icc (x₀ - h) (x₀ + h) ⊆ Icc (x₀ - a) (x₀ + a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hyc : ContinuousOn y (Icc (x₀ - h) (x₀ + h)) :=
    fun x hx => (hy.2 x hx).2.continuousWithinAt
  have h1 := (integral_equation hx₀ (hf.mono (prod_mono_left hs)) hyc
    fun x hx => (hy.2 x hx).1).1 ⟨hy.1, fun x hx => (hy.2 x hx).2⟩
  refine picard_iterates (v := fun _ => y) hf hM hL0 hL ha hb
    continuousOn_const hyc (fun x _ => mem_closedBall_self hb0)
    (fun x hx => (hy.2 x hx).1) (fun n x _ => rfl) (fun _ => h1)
    (fun x hx => ?_) n
  rw [← dist_eq_norm, dist_comm]
  exact (hy.2 x hx).1

/-- **No box is needed when the Lipschitz condition holds for all `y`.** Let
`f` be continuous for `x ∈ [c, d]` and all `y`, and let
`‖f(x, y) - f(x, z)‖ ≤ L ‖y - z‖`. Then the problem `y' = f(x, y)`,
`y(x₀) = y₀` has exactly one solution on the whole interval `[c, d]`. -/
theorem picard_global {f : ℝ → E → E} {c d x₀ L : ℝ} (y₀ : E)
    (hx₀ : x₀ ∈ Icc c d)
    (hf : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc c d ×ˢ univ))
    (hL : ∀ x ∈ Icc c d, ∀ y z, ‖f x y - f x z‖ ≤ L * ‖y - z‖) :
    ∃ y : ℝ → E, (y x₀ = y₀ ∧ ∀ x ∈ Icc c d,
        HasDerivWithinAt y (f x (y x)) (Icc c d) x) ∧
      ∀ z : ℝ → E, (z x₀ = y₀ ∧ ∀ x ∈ Icc c d,
        HasDerivWithinAt z (f x (z x)) (Icc c d) x) →
      ∀ x ∈ Icc c d, z x = y x := by
  have hcd : c ≤ d := hx₀.1.trans hx₀.2
  -- a Lipschitz constant that is not negative
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc c d, ∀ y z,
      ‖f x y - f x z‖ ≤ K * ‖y - z‖ := ⟨|L|, abs_nonneg L, fun x hx y z =>
    (hL x hx y z).trans (mul_le_mul_of_nonneg_right (le_abs_self L)
      (norm_nonneg _))⟩
  have hc : ∀ w : ℝ → E, ContinuousOn w (Icc c d) →
      ContinuousOn (fun t => f t (w t)) (Icc c d) := fun w hw =>
    hf.comp (continuousOn_id.prodMk hw) fun t ht => ⟨ht, trivial⟩
  have he : ∀ u : C(Icc c d, E), Continuous (IccExtend hcd u) :=
    fun u => u.continuous.Icc_extend'
  have hi : ∀ (u : C(Icc c d, E)), ∀ x ∈ Icc c d,
      IntervalIntegrable (fun t => f t (IccExtend hcd u t))
        MeasureTheory.volume x₀ x := fun u x hx =>
    ((hc _ (he u).continuousOn).mono
      (uIcc_subset_Icc hx₀ hx)).intervalIntegrable
  -- the map `P` on the complete space of the continuous functions
  let P : C(Icc c d, E) → C(Icc c d, E) := fun u =>
    ⟨fun x => y₀ + ∫ t in x₀..x, f t (IccExtend hcd u t),
      (continuousOn_const.add (primitive_continuous
        (hc _ (he u).continuousOn) hx₀)).domRestrict⟩
  have hP : ∀ (n : ℕ) (u v : C(Icc c d, E)) (x : Icc c d),
      ‖(P^[n] u) x - (P^[n] v) x‖ ≤
        (K * |(x : ℝ) - x₀|) ^ n / n.factorial * dist u v := by
    intro n u v
    induction n with
    | zero =>
      intro x
      simpa [← dist_eq_norm] using ContinuousMap.dist_apply_le_dist x
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine integral_step hK0 dist_nonneg (hi _ x x.2) (hi _ x x.2)
        fun t ht => ?_
      have ht' := uIcc_subset_Icc hx₀ x.2 (uIoc_subset_uIcc ht)
      refine (hK t ht' _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [IccExtend_of_mem hcd _ ht', IccExtend_of_mem hcd _ ht']
      exact ih ⟨t, ht'⟩
  obtain ⟨m, hm⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop
    (K * (d - c))).eventually (gt_mem_nhds one_pos)).exists
  have hq0 : 0 ≤ (K * (d - c)) ^ m / m.factorial := by
    have : 0 ≤ d - c := by linarith
    positivity
  have : Nonempty C(Icc c d, E) := ⟨ContinuousMap.const _ y₀⟩
  obtain ⟨p, hp, huniq⟩ := iterate_contracts (T := P) (m := m) hq0 hm
    fun u v => (ContinuousMap.dist_le (by positivity)).2 fun x => by
      rw [dist_eq_norm]
      refine (hP m u v x).trans ?_
      have : |(x : ℝ) - x₀| ≤ d - c := by
        rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2, hx₀.1, hx₀.2]
      gcongr
  have hpx : ∀ x ∈ Icc c d, IccExtend hcd p x =
      y₀ + ∫ t in x₀..x, f t (IccExtend hcd p t) := fun x hx => by
    conv_lhs => rw [IccExtend_of_mem hcd _ hx, ← hp]
    rfl
  refine ⟨IccExtend hcd p, (integral_equation hx₀ hf (he p).continuousOn
    fun _ _ => trivial).2 hpx, fun z hz x hx => ?_⟩
  have hzc : ContinuousOn z (Icc c d) :=
    fun x hx => (hz.2 x hx).continuousWithinAt
  have hzx := (integral_equation hx₀ hf hzc fun _ _ => trivial).1 hz
  have hfix := huniq ⟨(Icc c d).domRestrict z, hzc.domRestrict⟩ (by
    ext x
    refine Eq.trans ?_ (hzx x x.2).symm
    refine congrArg (y₀ + ·) (intervalIntegral.integral_congr fun t ht => ?_)
    have ht' := uIcc_subset_Icc hx₀ x.2 ht
    simp only [IccExtend_of_mem hcd _ ht']
    rfl)
  rw [IccExtend_of_mem hcd _ hx, ← hfix]
  rfl

/-- **Linear systems** `y' = A(x) y` with a continuous `A` on `[c, d]` have
exactly one solution on the whole interval for every initial value: the
largest value of `‖A(x)‖` is a Lipschitz constant for all `y`. -/
theorem linear_system {A : ℝ → E →L[ℝ] E} {c d x₀ : ℝ} (y₀ : E)
    (hx₀ : x₀ ∈ Icc c d) (hA : ContinuousOn A (Icc c d)) :
    ∃ y : ℝ → E, (y x₀ = y₀ ∧ ∀ x ∈ Icc c d,
        HasDerivWithinAt y (A x (y x)) (Icc c d) x) ∧
      ∀ z : ℝ → E, (z x₀ = y₀ ∧ ∀ x ∈ Icc c d,
        HasDerivWithinAt z (A x (z x)) (Icc c d) x) →
      ∀ x ∈ Icc c d, z x = y x := by
  obtain ⟨p, -, hp⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀⟩ hA.norm
  refine picard_global (f := fun x y => A x y) (L := ‖A p‖) y₀ hx₀ ?_
    fun x hx y z => ?_
  · have h1 : ContinuousOn (fun q : ℝ × E => A q.1) (Icc c d ×ˢ univ) :=
      hA.comp continuousOn_fst fun q hq => hq.1
    exact h1.clm_apply continuousOn_snd
  · rw [← map_sub]
    exact ((A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hp hx) (norm_nonneg _))

end Picard

/-- **When does the Lipschitz condition hold?** For a real `y` it is enough
that `f` has a derivative `f'` with respect to `y` that is continuous on the
box. Its largest absolute value on the box is a Lipschitz constant. -/
theorem derivative_lipschitz {f f' : ℝ → ℝ → ℝ} {x₀ y₀ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ Icc (y₀ - b) (y₀ + b),
      HasDerivWithinAt (f x) (f' x y) (Icc (y₀ - b) (y₀ + b)) y)
    (hc : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2)
      (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b))) :
    ∃ L, IsGreatest ((fun p : ℝ × ℝ => |f' p.1 p.2|) ''
        (Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b))) L ∧
      ∀ x ∈ Icc (x₀ - a) (x₀ + a), ∀ y ∈ Icc (y₀ - b) (y₀ + b),
        ∀ z ∈ Icc (y₀ - b) (y₀ + b), |f x y - f x z| ≤ L * |y - z| := by
  obtain ⟨L, hL⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hc.abs).exists_isGreatest ⟨_, mem_image_of_mem _
      (⟨⟨by simpa, by simpa⟩, ⟨by simpa, by simpa⟩⟩ :
        (x₀, y₀) ∈ Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b))⟩
  exact ⟨L, hL, fun x hx => derivative_test (hd x hx) fun y hy =>
    hL.2 (mem_image_of_mem _ (mk_mem_prod hx hy))⟩

/-- **Picard's iterations of `y' = y` are the partial sums of the series of
`eˣ`**: `uₙ(x) = 1 + x + x²/2! + … + xⁿ/n!`; they tend to `eˣ`. -/
theorem picard_exponential (x : ℝ) :
    (∀ n, picardIter (fun _ y => y) 0 1 n x =
      ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)) ∧
    Tendsto (fun n => picardIter (fun _ y => y) 0 1 n x) atTop
      (𝓝 (Real.exp x)) := by
  have h : ∀ n x, picardIter (fun _ y => y) 0 1 n x =
      ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro x; simp [picardIter]
    | succ n ih =>
      intro x
      have h1 : ∀ k : ℕ, ∫ t in (0 : ℝ)..x, t ^ k / (k.factorial : ℝ) =
          x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        intro k
        rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
        push_cast
        have : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        simp
      rw [picardIter, Finset.sum_range_succ', add_comm]
      simp only [ih]
      rw [intervalIntegral.integral_finsetSum fun k _ =>
        (by fun_prop : Continuous fun t : ℝ =>
          t ^ k / (k.factorial : ℝ)).intervalIntegrable _ _]
      simp [h1]
  refine ⟨fun n => h n x, ?_⟩
  simp only [h]
  have h1 := (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at h1
  exact (tendsto_add_atTop_iff_nat 1).2 h1

/-- At `x = 1` the iterations are `1, 2, 5/2, 8/3, 65/24, 163/60, 1957/720`;
the last is `2.71805…`, and `e = 2.71828…`. -/
theorem picard_at_one (u : ℕ → ℝ → ℝ)
    (hu : u = picardIter (fun _ y => y) 0 1) : u 0 1 = 1 ∧ u 1 1 = 2 ∧
    u 2 1 = 5 / 2 ∧ u 3 1 = 8 / 3 ∧ u 4 1 = 65 / 24 ∧ u 5 1 = 163 / 60 ∧
    u 6 1 = 1957 / 720 ∧ (2.71805 < (1957 : ℝ) / 720 ∧
    (1957 : ℝ) / 720 < 2.71806) ∧
    2.71828 < Real.exp 1 ∧ Real.exp 1 < 2.71829 := by
  subst hu
  simp only [(picard_exponential 1).1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by norm_num, by norm_num⟩,
    by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩ <;>
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The function `2√|y|` satisfies no Lipschitz condition at `0`: near `0`
the quotient `(2√y - 0)/(y - 0) = 2/√y` exceeds every `L`. -/
theorem not_lipschitz (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ Ioo 0 δ, L * |y - 0| < |2 * √|y| - 2 * √(|(0 : ℝ)|)| := by
  obtain ⟨s, h1, h2⟩ : ∃ s : ℝ, 0 < s ∧ s < min (√δ) (1 / (|L| + 1)) :=
    exists_between (lt_min (Real.sqrt_pos.2 hδ) (by positivity))
  have h3 := lt_min_iff.1 h2
  have h4 : s * (|L| + 1) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at h3; exact h3.2
  have h5 : s ^ 2 < δ := by
    calc s ^ 2 < √δ ^ 2 := by gcongr; exact h3.1
      _ = δ := Real.sq_sqrt hδ.le
  refine ⟨s ^ 2, ⟨by positivity, h5⟩, ?_⟩
  rw [abs_zero, Real.sqrt_zero, mul_zero, sub_zero, sub_zero,
    abs_of_pos (by positivity : 0 < s ^ 2), Real.sqrt_sq h1.le,
    abs_of_pos (by positivity)]
  have h6 : L * s ≤ |L| * s := by gcongr; exact le_abs_self L
  nlinarith

/-- **What `P` does there.** For `y' = 2√|y|`, `y(0) = 0` the map `P` sends
the parabola `c x²` to `√c x²` (`c ≥ 0`, `x ≥ 0`). So it acts on the
parabolas as `c ↦ √c`, which has two fixed points, `c = 0` and `c = 1`, and
from every `c > 0`, however small, its iterates lead to `1`. -/
theorem picard_on_parabolas :
    (∀ c x : ℝ, 0 ≤ c → 0 ≤ x →
      0 + ∫ t in 0..x, 2 * √|c * t ^ 2| = √c * x ^ 2) ∧
    (∀ c : ℝ, 0 ≤ c → (√c = c ↔ c = 0 ∨ c = 1)) ∧
    ∀ c : ℝ, 0 < c → Tendsto (fun n => Real.sqrt^[n] c) atTop (𝓝 1) := by
  refine ⟨fun c x hc hx => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have h : ∫ t in 0..x, 2 * √|c * t ^ 2| = ∫ t in 0..x, 2 * √c * t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hx] at ht
      rw [abs_of_nonneg (by positivity), Real.sqrt_mul hc,
        Real.sqrt_sq ht.1, mul_assoc]
    rw [zero_add, h, intervalIntegral.integral_const_mul, integral_id]
    ring
  · rw [Real.sqrt_eq_iff_mul_self_eq hc hc]
    constructor
    · intro h
      rcases eq_or_ne c 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ h0 (h.symm.trans (mul_one c).symm))
    · rintro (rfl | rfl) <;> norm_num
  · have h : ∀ n : ℕ, Real.sqrt^[n] c = c ^ ((1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hc.le, pow_succ]
    simp only [h]
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    have h2 := (Real.continuous_const_rpow hc.ne').tendsto 0
    rw [Real.rpow_zero] at h2
    exact h2.comp h1

/-! ## Compactness -/

/-- **Compactness by sequences**: every sequence of points of `K` has a
subsequence that converges to a point of `K`. (`IsCompact` is Mathlib's
word for a compact set.) -/
theorem compact_iff_sequences {K : Set X} : IsCompact K ↔
    ∀ u : ℕ → X, (∀ n, u n ∈ K) → ∃ p ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => u (φ n)) atTop (𝓝 p) :=
  isCompact_iff_isSeqCompact.trans
    ⟨fun h _ hu => h hu, fun h _ hu => h _ hu⟩

/-- **Compactness by covers**: from every family `S` of open sets that
covers `K` one can choose finitely many that already cover `K`. -/
theorem compact_iff_covers {K : Set X} : IsCompact K ↔
    ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → K ⊆ ⋃₀ S →
      ∃ T ⊆ S, T.Finite ∧ K ⊆ ⋃₀ T := by
  constructor
  · intro h S hS hK
    rw [sUnion_eq_biUnion] at hK
    obtain ⟨T, hT, hfin, hKT⟩ :=
      h.elim_finite_subcover_image (c := fun U => U) hS hK
    exact ⟨T, hT, hfin, by rwa [sUnion_eq_biUnion]⟩
  · intro h
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hK
    obtain ⟨T, hT, hfin, hKT⟩ := h (range U)
      (by rintro _ ⟨i, rfl⟩; exact hU i) (by rwa [sUnion_range])
    obtain ⟨t, rfl⟩ := hfin.exists_finset_coe
    choose g hg using fun V : t => hT V.2
    classical
    refine ⟨t.attach.image g, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := hKT hx
    refine mem_iUnion₂.2 ⟨g ⟨V, hV⟩, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    · rw [hg ⟨V, hV⟩]; exact hxV

/-- **The two definitions agree** in every metric space: subsequences and
finite subcovers. -/
theorem two_definitions (K : Set X) :
    (∀ u : ℕ → X, (∀ n, u n ∈ K) → ∃ p ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => u (φ n)) atTop (𝓝 p)) ↔
    ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → K ⊆ ⋃₀ S →
      ∃ T ⊆ S, T.Finite ∧ K ⊆ ⋃₀ T :=
  compact_iff_sequences.symm.trans compact_iff_covers

/-- The first step from sequences to covers (**Lebesgue's number**): if open
sets cover the compact set `K`, then for some `r > 0` every ball of radius
`r` around a point of `K` lies in one of them. -/
theorem lebesgue_number {K : Set X} (hK : IsCompact K) {S : Set (Set X)}
    (hS : ∀ U ∈ S, IsOpen U) (hcov : K ⊆ ⋃₀ S) :
    ∃ r > 0, ∀ x ∈ K, ∃ U ∈ S, ball x r ⊆ U :=
  lebesgue_number_lemma_of_metric_sUnion hK hS hcov

/-- The second step: for every `r > 0`, finitely many balls of radius `r`
with centres in the compact set `K` cover it. -/
theorem finitely_many_balls {K : Set X} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) : ∃ t ⊆ K, t.Finite ∧ K ⊆ ⋃ x ∈ t, ball x r :=
  hK.finite_cover_balls hr

/-- The interval `(0, 1]` is not compact. The sequence `1, 1/2, 1/3, …` has
no subsequence with a limit in it, and from the open sets `(1/n, 2)`, which
cover it, no finite number covers it. -/
theorem half_open_not_compact : ¬ IsCompact (Ioc (0 : ℝ) 1) ∧
    (¬ ∃ p ∈ Ioc (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 p)) ∧
    Ioc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 1)) 2 ∧
    ¬ ∃ t : Finset ℕ, Ioc (0 : ℝ) 1 ⊆ ⋃ n ∈ t, Ioo (1 / ((n : ℝ) + 1)) 2 := by
  have h2 : ¬ ∃ p ∈ Ioc (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 p) := by
    rintro ⟨p, hp, φ, hφ, h⟩
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφ.tendsto_atTop
    exact hp.1.ne' (tendsto_nhds_unique h h0)
  refine ⟨fun h => h2 ?_, h2, fun x hx => ?_, ?_⟩
  · refine compact_iff_sequences.1 h (fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
    exact half_open_not_complete.2.1
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
    exact mem_iUnion.2 ⟨n, hn, by linarith [hx.2]⟩
  · rintro ⟨t, ht⟩
    obtain ⟨N, hN⟩ := t.exists_nat_subset_range
    have hx : 1 / ((N : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
      half_open_not_complete.2.1 N
    obtain ⟨n, hn, h1⟩ := mem_iUnion₂.1 (ht hx)
    have h3 : n < N := Finset.mem_range.1 (hN hn)
    have h4 : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have : (n : ℝ) ≤ N := by exact_mod_cast h3.le
      gcongr
    exact absurd h1.1 (not_lt.2 h4)

/-- In every metric space a compact set is closed and bounded. -/
theorem compact_closed_bounded {K : Set X} (hK : IsCompact K) :
    IsClosed K ∧ ∀ p : X, ∃ R, ∀ x ∈ K, dist x p ≤ R :=
  ⟨hK.isClosed, fun p => (isBounded_iff_subset_closedBall p).1 hK.isBounded⟩

/-- **The theorem of Heine and Borel**: a set in `ℝⁿ` is compact exactly
when it is closed and bounded. -/
theorem heine_borel {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompact K ↔ IsClosed K ∧ ∃ R : ℝ, ∀ x ∈ K, ‖x‖ ≤ R := by
  rw [Metric.isCompact_iff_isClosed_bounded, isBounded_iff_forall_norm_le]

/-- **The rotations form a compact set**: the matrices with `AᵀA = I` and
`det A = 1` (in every dimension) are given by equations, so the set is
closed, and all entries lie between `-1` and `1`. -/
theorem rotations_compact (n : ℕ) :
    IsCompact {A : Matrix (Fin n) (Fin n) ℝ | A.transpose * A = 1 ∧
      A.det = 1} ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose * A = 1 →
      ∀ i j, |A i j| ≤ 1 := by
  have hb : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose * A = 1 →
      ∀ i j, |A i j| ≤ 1 := by
    intro A hA i j
    have h1 : ∑ k, A k j ^ 2 = 1 := by
      have h2 := congrFun (congrFun hA j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
      simpa [Matrix.transpose_apply, sq] using h2
    have h3 : A i j ^ 2 ≤ ∑ k, A k j ^ 2 :=
      Finset.single_le_sum (f := fun k => A k j ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  refine ⟨?_, hb⟩
  have hbox : IsCompact (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n =>
      Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun A hA => ?_
  · exact (isClosed_eq (f := fun A : Matrix (Fin n) (Fin n) ℝ =>
      A.transpose * A) (by fun_prop) continuous_const).inter
      (isClosed_eq (f := fun A : Matrix (Fin n) (Fin n) ℝ => A.det)
        (by fun_prop) continuous_const)
  · exact fun i _ j _ => abs_le.1 (hb A hA.1 i j)

/-- **Shears and squeezes run to infinity**: the shears `(1 s; 0 1)` and the
squeezes `(eˢ 0; 0 e⁻ˢ)`, `s` real, do not form a compact set. -/
theorem shears_squeezes_escape :
    ¬ IsCompact {A : Matrix (Fin 2) (Fin 2) ℝ | ∃ s : ℝ, A = !![1, s; 0, 1]} ∧
    ¬ IsCompact {A : Matrix (Fin 2) (Fin 2) ℝ |
      ∃ s : ℝ, A = !![Real.exp s, 0; 0, Real.exp (-s)]} := by
  constructor
  · intro h
    have h1 := (h.image (f := fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1)
      (by fun_prop)).isBounded
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h1
    have h2 := hR (|R| + 1) ⟨!![1, |R| + 1; 0, 1], ⟨_, rfl⟩, by simp⟩
    rw [Real.norm_eq_abs] at h2
    linarith [le_abs_self (|R| + 1), le_abs_self R]
  · intro h
    have h1 := (h.image (f := fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0)
      (by fun_prop)).isBounded
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h1
    have h2 := hR (Real.exp |R|)
      ⟨!![Real.exp |R|, 0; 0, Real.exp (-|R|)], ⟨_, rfl⟩, by simp⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2
    linarith [Real.add_one_le_exp |R|, le_abs_self R]

/-- **The space `ℓ²`** of the sequences with a finite sum of squares: the
unit vectors `eₙ` have length `1`, and any two of them are at the distance
`√2` from one another. -/
theorem l2_unit_vectors : (∀ n : ℕ,
      ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)‖ = 1) ∧
    ∀ m n : ℕ, m ≠ n → dist (lp.single 2 m (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)
      (lp.single 2 n (1 : ℝ)) = √2 := by
  have h1 : ∀ n : ℕ,
      ‖(lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)‖ = 1 := fun n => by
    rw [lp.norm_single (by norm_num)]; simp
  refine ⟨h1, fun m n hmn => ?_⟩
  have h2 : ‖(lp.single 2 m (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) -
      lp.single 2 n (1 : ℝ)‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, h1, h1, lp.inner_single_left]
    simp [lp.single_apply, hmn]
    norm_num
  rw [dist_eq_norm, ← h2, Real.sqrt_sq (norm_nonneg _)]

/-- **In `ℓ²` closed and bounded is not enough**: the closed unit ball is
closed and bounded and not compact, because no subsequence of `e₁, e₂, …`
is a Cauchy sequence. -/
theorem l2_ball_not_compact :
    IsClosed (closedBall (0 : lp (fun _ : ℕ => ℝ) 2) 1) ∧
    Bornology.IsBounded (closedBall (0 : lp (fun _ : ℕ => ℝ) 2) 1) ∧
    ¬ IsCompact (closedBall (0 : lp (fun _ : ℕ => ℝ) 2) 1) := by
  refine ⟨isClosed_closedBall, isBounded_closedBall, fun h => ?_⟩
  obtain ⟨p, -, φ, hφ, hp⟩ := compact_iff_sequences.1 h
    (fun n => lp.single 2 n (1 : ℝ)) fun n => by
      rw [mem_closedBall_zero_iff, l2_unit_vectors.1]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hp.cauchySeq 1 one_pos
  have h1 := hN N le_rfl (N + 1) (by lia)
  rw [l2_unit_vectors.2 _ _ (hφ (Nat.lt_succ_self N)).ne] at h1
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- In general (Riesz): the closed unit ball of a normed space is compact
exactly when the space has a finite dimension. -/
theorem compact_ball_iff_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsCompact (closedBall (0 : E) 1) ↔ FiniteDimensional ℝ E := by
  constructor
  · exact fun h => FiniteDimensional.of_isCompact_closedBall ℝ one_pos h
  · intro h
    have := FiniteDimensional.proper ℝ E
    exact isCompact_closedBall _ _

/-! ## What compactness gives -/

/-- **The image of a compact set** under a continuous map is compact. -/
theorem image_compact {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) : IsCompact (f '' K) :=
  hK.image_of_continuousOn hf

/-- **The largest and the smallest value**: a continuous real function on a
compact set that is not empty attains both. -/
theorem largest_value {f : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (hf : ContinuousOn f K) :
    (∃ p ∈ K, ∀ x ∈ K, f x ≤ f p) ∧ ∃ q ∈ K, ∀ x ∈ K, f q ≤ f x := by
  obtain ⟨p, hp, h1⟩ := hK.exists_isMaxOn hne hf
  obtain ⟨q, hq, h2⟩ := hK.exists_isMinOn hne hf
  exact ⟨⟨p, hp, fun x hx => h1 hx⟩, ⟨q, hq, fun x hx => h2 hx⟩⟩

/-- A continuous function that is positive on a compact set stays above a
positive constant there. -/
theorem positive_minimum {f : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨-, q, hq, h⟩ := largest_value hK hne hf
    exact ⟨f q, hpos q hq, h⟩

/-- **Uniform continuity**: on a compact set one `δ` serves for all points. -/
theorem uniformly_continuous {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      dist (f x) (f y) < ε :=
  Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf)

/-- **The nearest point**: a compact set that is not empty contains, for
every point `x` of the space, a point that is nearest to `x`. -/
theorem nearest_point {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (x : X) : ∃ p ∈ K, ∀ y ∈ K, dist x p ≤ dist x y :=
  (largest_value hK hne (by fun_prop : Continuous fun y => dist x y
    ).continuousOn).2

/-- In `ℝⁿ` it is enough that the set is closed: only the points in one ball
around `x` can be the nearest ones. -/
theorem nearest_in_space {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsClosed A) (hne : A.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ p ∈ A, ∀ y ∈ A, dist x p ≤ dist x y := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨p, hp, h⟩ := nearest_point
    ((isCompact_closedBall x (dist a x)).inter_left hA)
    ⟨a, ha, mem_closedBall.2 le_rfl⟩ x
  refine ⟨p, hp.1, fun y hy => ?_⟩
  by_cases hy' : dist y x ≤ dist a x
  · exact h y ⟨hy, hy'⟩
  · have h1 := h a ⟨ha, mem_closedBall.2 le_rfl⟩
    rw [dist_comm x a] at h1
    rw [dist_comm x y]
    linarith [not_le.1 hy']

/-- The interval `(0, 1]` has no point nearest to `0`: every point of it has
a nearer one. -/
theorem no_nearest_point : ∀ p ∈ Ioc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1,
    dist 0 y < dist 0 p := by
  intro p hp
  refine ⟨p / 2, ⟨by linarith [hp.1], by linarith [hp.1, hp.2]⟩, ?_⟩
  have h1 := hp.1
  rw [dist_zero_left, dist_zero_left, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos h1, abs_of_pos (by linarith)]
  linarith

/-- **The inverse is continuous for free**: if a continuous map is injective
on a compact set `K`, then its inverse is continuous on the image. -/
theorem inverse_continuous [Nonempty X] {f : X → Y} {K : Set X}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    have h1 : Function.invFunOn f K (f x) = x := hinj.leftInvOn_invFunOn hx
    rw [mem_preimage, h1] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxC, hx⟩, rfl⟩, -⟩
    have h1 : Function.invFunOn f K (f x) = x := hinj.leftInvOn_invFunOn hx
    exact ⟨by rw [mem_preimage, h1]; exact hxC, ⟨x, hx, rfl⟩⟩

/-- Without compactness it fails: `t ↦ (cos t, sin t)` carries `[0, 2π)`
one-to-one and continuously onto the unit circle, and the inverse is not
continuous at `(1, 0)`: points that are near on the circle, just above and
just below, come from the two ends. -/
theorem circle_tears :
    let f : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
    Continuous f ∧ InjOn f (Ico 0 (2 * Real.pi)) ∧
    f '' Ico 0 (2 * Real.pi) = {p | p.1 ^ 2 + p.2 ^ 2 = 1} ∧
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ico 0 (2 * Real.pi)) ∧
      Tendsto (fun n => f (u n)) atTop (𝓝 (f 0)) ∧
      ¬ Tendsto u atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  intro f
  have hf : Continuous f := by fun_prop
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have h1 : Real.cos s = Real.cos t := congrArg Prod.fst hst
    have h2 : Real.sin s = Real.sin t := congrArg Prod.snd hst
    have h3 : (s : Real.Angle) = t := Real.Angle.cos_sin_inj h1 h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h3
    have h4 : (k : ℝ) < 1 := by
      by_contra h
      nlinarith [hs.1, hs.2, ht.1, ht.2, not_lt.1 h]
    have h5 : (-1 : ℝ) < k := by
      by_contra h
      nlinarith [hs.1, hs.2, ht.1, ht.2, not_lt.1 h]
    have h6 : k = 0 := by
      have h4' : k < 1 := by exact_mod_cast h4
      have h5' : -1 < k := by exact_mod_cast h5
      lia
    rw [h6] at hk; simp at hk; linarith
  · ext p
    constructor
    · rintro ⟨t, -, rfl⟩
      exact Real.cos_sq_add_sin_sq t
    · intro hp
      obtain ⟨a, ha⟩ : ∃ a : ℝ, f a = p := by
        have h1 : ‖(⟨p.1, p.2⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
          have : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
          linarith
        refine ⟨Complex.arg ⟨p.1, p.2⟩, ?_⟩
        have h2 := Complex.norm_mul_cos_arg ⟨p.1, p.2⟩
        have h3 := Complex.norm_mul_sin_arg ⟨p.1, p.2⟩
        rw [h1, one_mul] at h2 h3
        exact Prod.ext h2 h3
      refine ⟨toIcoMod Real.two_pi_pos 0 a, ?_, ?_⟩
      · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 a
      · rw [← ha, toIcoMod]
        have h1 : a - toIcoDiv Real.two_pi_pos 0 a • (2 * Real.pi) =
          a - (toIcoDiv Real.two_pi_pos 0 a) * (2 * Real.pi) := by simp
        rw [h1]
        exact Prod.ext (Real.cos_sub_int_mul_two_pi a _)
          (Real.sin_sub_int_mul_two_pi a _)
  · refine ⟨fun n => 2 * Real.pi - 1 / ((n : ℝ) + 1), fun n => ?_, ?_, ?_⟩
    · have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h2 := (half_open_not_complete.2.1 n).2
      constructor <;> linarith [Real.pi_gt_three]
    · have h1 : Tendsto (fun n : ℕ => 2 * Real.pi - 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (2 * Real.pi - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (hf.tendsto _).comp h1
      have h3 : f (2 * Real.pi - 0) = f 0 := by simp [f]
      rwa [h3] at h2
    · intro h
      have h1 : Tendsto (fun n : ℕ => 2 * Real.pi - 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (2 * Real.pi - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      have := tendsto_nhds_unique h h1
      linarith

/-! ## Connectedness -/

/-- **The definition of a connected set** `A`: as a metric space of its own it
is not the union of two disjoint open sets, both not empty. (`IsPreconnected`
is Mathlib's word; the empty set is allowed.) -/
theorem connected_iff {A : Set X} : IsPreconnected A ↔
    ¬ ∃ U V : Set A, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      U ∪ V = univ ∧ U ∩ V = ∅ := by
  rw [isPreconnected_iff_preconnectedSpace]
  constructor
  · rintro h ⟨U, V, hU, hV, h1, h2, h3, h4⟩
    have h5 := h.isPreconnected_univ U V hU hV h3.ge
      (by simpa using h1) (by simpa using h2)
    rw [h4] at h5
    simp at h5
  · intro h
    refine ⟨fun U V hU hV h3 h1 h2 => ?_⟩
    by_contra h4
    rw [univ_inter, not_nonempty_iff_eq_empty] at h4
    exact h ⟨U, V, hU, hV, by simpa using h1, by simpa using h2,
      univ_subset_iff.1 h3, h4⟩

/-- **The connected sets of the line are the intervals**: the sets that
contain with two points everything between them. -/
theorem connected_on_line {A : Set ℝ} :
    IsPreconnected A ↔ ∀ x ∈ A, ∀ y ∈ A, Icc x y ⊆ A := by
  rw [isPreconnected_iff_ordConnected]
  exact ⟨fun h x hx y hy => h.out hx hy, fun h => ⟨fun x hx y hy =>
    h x hx y hy⟩⟩

/-- **The image of a connected set** under a continuous map is connected; so
a continuous real function takes on a connected set, with two values, every
value between them. -/
theorem image_connected {A : Set X} (hA : IsPreconnected A) :
    (∀ f : X → Y, ContinuousOn f A → IsPreconnected (f '' A)) ∧
    ∀ f : X → ℝ, ContinuousOn f A → ∀ x ∈ A, ∀ y ∈ A,
      ∀ c ∈ Icc (f x) (f y), ∃ z ∈ A, f z = c :=
  ⟨fun f hf => hA.image f hf, fun _ hf _ hx _ hy _ hc =>
    hA.intermediate_value hx hy hf hc⟩

/-- **A continuous function whose values are integers is constant** on every
connected set. -/
theorem integer_is_constant {A : Set X} (hA : IsPreconnected A) {N : X → ℝ}
    (hN : ContinuousOn N A) (hint : ∀ x ∈ A, ∃ k : ℤ, N x = k) :
    ∀ x ∈ A, ∀ y ∈ A, N x = N y := by
  have key : ∀ x ∈ A, ∀ y ∈ A, ¬ N x < N y := by
    intro x hx y hy hlt
    obtain ⟨k, hk⟩ := hint x hx
    obtain ⟨l, hl⟩ := hint y hy
    have h1 : k < l := by rw [hk, hl] at hlt; exact_mod_cast hlt
    have h2 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h1
    obtain ⟨z, hz, hNz⟩ := hA.intermediate_value hx hy hN
      (show (k : ℝ) + 1 / 2 ∈ Icc (N x) (N y) by
        rw [hk, hl]; constructor <;> linarith)
    obtain ⟨m, hm⟩ := hint z hz
    rw [hm] at hNz
    have h3 : (k : ℝ) < m := by linarith
    have h4 : (m : ℝ) < k + 1 := by linarith
    have h3' : k < m := by exact_mod_cast h3
    have h4' : m < k + 1 := by exact_mod_cast h4
    lia
  intro x hx y hy
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- **A mirror cannot be deformed into the identity.** Along a continuous
path of invertible matrices the sign of the determinant is constant; so no
such path leads from the identity to a matrix with a negative determinant,
in particular to a mirror. -/
theorem mirror_unreachable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hdet : ∀ t ∈ Icc (0 : ℝ) 1,
      (A t).det ≠ 0) (h0 : A 0 = 1) : 0 < (A 1).det := by
  have hd : ContinuousOn (fun t => (A t).det) (Icc 0 1) :=
    (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
      M.det).comp_continuousOn hA
  by_contra h
  obtain ⟨t, ht, h1⟩ := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
    ).intermediate_value (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one) hd
    (show (0 : ℝ) ∈ Icc (A 1).det (A 0).det by
      rw [h0, Matrix.det_one]; exact ⟨not_lt.1 h, zero_le_one⟩)
  exact hdet t ht h1

/-- **The winding number jumps only where the curve meets the point**: the
circle `z = c + e^{it}`, `0 ≤ t ≤ 2π`, winds once around `0` when `|c| < 1`
and not at all when `|c| > 1`; the integral `(1/2πi) ∮ dz/z` is `1` and `0`.
-/
theorem winding_of_circle (c : ℂ) :
    (‖c‖ < 1 → (∮ z in C(c, 1), z⁻¹) / (2 * Real.pi * Complex.I) = 1) ∧
    (1 < ‖c‖ → (∮ z in C(c, 1), z⁻¹) / (2 * Real.pi * Complex.I) = 0) := by
  constructor
  · intro hc
    have h := circleIntegral.integral_sub_inv_of_mem_ball (c := c) (w := 0)
      (R := 1) (by simpa using hc)
    simp only [sub_zero] at h
    rw [h]
    exact div_self Complex.two_pi_I_ne_zero
  · intro hc
    have h : (∮ z in C(c, 1), z⁻¹) = 0 := by
      refine DiffContOnCl.circleIntegral_eq_zero zero_le_one ?_
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c one_ne_zero]
      intro z hz
      have h0 : z ≠ 0 := by
        rintro rfl
        rw [mem_closedBall, dist_zero_left] at hz
        linarith
      exact (differentiableAt_inv h0).differentiableWithinAt
    rw [h, zero_div]

/-- A set in which every two points are joined by a path (a continuous image
of `[0, 1]`) is connected; for open sets in `ℝⁿ` the converse is true. -/
theorem path_connected :
    (∀ A : Set X, IsPathConnected A → IsConnected A) ∧
    ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      (IsConnected U ↔ IsPathConnected U) :=
  ⟨fun _ h => h.isConnected, fun _ _ hU =>
    hU.isConnected_iff_isPathConnected⟩

/-- One point divides the line, but not the plane or a space of higher
dimension: `ℝ` without `p` is not connected, and `ℝⁿ` without `p` is path
connected for `n ≥ 2`. -/
theorem punctured_space :
    (∀ p : ℝ, ¬ IsPreconnected ({p}ᶜ : Set ℝ)) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ p : EuclideanSpace ℝ (Fin n),
      IsPathConnected ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro p h
    have h1 := connected_on_line.1 h (p - 1) (by simp) (p + 1) (by simp)
      (show p ∈ Icc (p - 1) (p + 1) by constructor <;> linarith)
    exact h1 rfl
  · intro n hn p
    refine isPathConnected_compl_singleton_of_one_lt_rank ?_ p
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn

/-- The square `[0, 1]²` stays path connected without any one of its points:
two points are joined directly, or by way of a third point beside their
line. -/
theorem punctured_square (p : ℝ × ℝ) :
    IsPathConnected (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 \ {p}) := by
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hK
  have hconv : Convex ℝ K := (convex_Icc 0 1).prod (convex_Icc 0 1)
  -- a segment in `K` that avoids `p`
  have hseg : ∀ a ∈ K, ∀ b ∈ K, p ∉ segment ℝ a b →
      JoinedIn (K \ {p}) a b := by
    intro a ha b hb hp
    refine JoinedIn.of_segment_subset fun z hz => ⟨hconv.segment_subset ha hb
      hz, ?_⟩
    rintro rfl
    exact hp hz
  -- the cross product shows whether three points lie on a line
  have hline : ∀ a c : ℝ × ℝ, p ∈ segment ℝ a c → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p.1 - a.1 = t * (c.1 - a.1) ∧ p.2 - a.2 = t * (c.2 - a.2) := by
    intro a c h
    rw [segment_eq_image'] at h
    obtain ⟨t, ht, h⟩ := h
    refine ⟨t, ht.1, ht.2, ?_, ?_⟩ <;> rw [← h] <;> simp
  rw [isPathConnected_iff]
  constructor
  · by_cases h : p = (0, 0)
    · exact ⟨(1, 1), by simp [hK], by simp [h]⟩
    · exact ⟨(0, 0), by simp [hK], by simpa using Ne.symm h⟩
  · rintro a ⟨ha, hap⟩ b ⟨hb, hbp⟩
    by_cases hp : p ∈ segment ℝ a b
    · -- a corner `c` of the square off the line through `a` and `b`
      have hab : a ≠ b := by
        rintro rfl
        rw [segment_same] at hp
        exact hap hp.symm
      obtain ⟨c, hc, hcr⟩ : ∃ c ∈ K, (b.1 - a.1) * (c.2 - a.2) -
          (b.2 - a.2) * (c.1 - a.1) ≠ 0 := by
        by_contra hno
        push Not at hno
        have h0 := hno (0, 0) (by simp [hK])
        have h1 := hno (1, 0) (by simp [hK])
        have h2 := hno (0, 1) (by simp [hK])
        simp only at h0 h1 h2
        exact hab (Prod.ext (by linarith) (by linarith))
      obtain ⟨s, hs0, hs1, e1, e2⟩ := hline a b hp
      have hs : s ≠ 0 := by
        rintro rfl
        exact hap (Prod.ext (by linarith) (by linarith))
      have hs' : s ≠ 1 := by
        rintro rfl
        exact hbp (Prod.ext (by linarith) (by linarith))
      have hac : p ∉ segment ℝ a c := by
        intro h
        obtain ⟨t, -, -, e3, e4⟩ := hline a c h
        have : s * ((b.1 - a.1) * (c.2 - a.2) -
            (b.2 - a.2) * (c.1 - a.1)) = 0 := by
          linear_combination (-(c.2 - a.2)) * e1 + (c.1 - a.1) * e2 +
            (c.2 - a.2) * e3 - (c.1 - a.1) * e4
        exact (mul_ne_zero hs hcr) this
      have hbc : p ∉ segment ℝ b c := by
        intro h
        obtain ⟨t, -, -, e3, e4⟩ := hline b c h
        have : (s - 1) * ((b.1 - a.1) * (c.2 - a.2) -
            (b.2 - a.2) * (c.1 - a.1)) = 0 := by
          linear_combination (-(c.2 - b.2)) * e1 + (c.1 - b.1) * e2 +
            (c.2 - b.2) * e3 - (c.1 - b.1) * e4
        exact (mul_ne_zero (sub_ne_zero.2 hs') hcr) this
      exact (hseg a ha c hc hac).trans (hseg b hb c hc hbc).symm
    · exact hseg a ha b hb hp

/-- **A segment is not a square**: no continuous map carries `[0, 1]`
one-to-one onto `[0, 1]²`. Compactness makes the inverse continuous; so the
square without the image of `1/2` would be mapped onto `[0, 1]` without
`1/2`, a connected set onto one that is not connected. -/
theorem segment_not_square : ¬ ∃ f : ℝ → ℝ × ℝ, ContinuousOn f (Icc 0 1) ∧
    InjOn f (Icc 0 1) ∧ f '' Icc 0 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨f, hf, hinj, him⟩
  have h1 := inverse_continuous isCompact_Icc hf hinj
  set g := Function.invFunOn f (Icc (0 : ℝ) 1) with hg
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1, g (f t) = t := fun t ht =>
    hinj.leftInvOn_invFunOn ht
  have h2 : g '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 \ {f (1 / 2)}) =
      Icc (0 : ℝ) 1 \ {1 / 2} := by
    ext t
    constructor
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      rw [← him] at hq
      obtain ⟨s, hs, rfl⟩ := hq
      rw [hleft s hs]
      exact ⟨hs, fun h => hq' (by rw [mem_singleton_iff.1 h]; rfl)⟩
    · rintro ⟨ht, ht'⟩
      refine ⟨f t, ⟨him ▸ mem_image_of_mem f ht, fun h => ht' ?_⟩,
        hleft t ht⟩
      exact hinj ht hhalf h
  have h3 : IsPreconnected (Icc (0 : ℝ) 1 \ {1 / 2}) := by
    rw [← h2]
    refine (punctured_square _).isConnected.isPreconnected.image g ?_
    exact h1.mono (by rw [him]; exact sdiff_subset)
  have h4 := connected_on_line.1 h3 0 (by norm_num) 1 (by norm_num)
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  exact h4.2 rfl

/-- The graph of `sin (1/x)`, `x > 0`, together with the segment from
`(0, -1)` to `(0, 1)`. -/
def sineCurve : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 = Real.sin (1 / p.1)} ∪
    {p | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1}

/-- As near to `0` as one likes `sin (1/x)` takes every value in `[-1, 1]`. -/
private theorem sine_values {y ε : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (hε : 0 < ε) : ∃ x ∈ Ioo 0 ε, Real.sin (1 / x) = y := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / ε + Real.pi) / (2 * Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hk
  have h1 := Real.neg_pi_div_two_le_arcsin y
  have h2 : 1 / ε < Real.arcsin y + k * (2 * Real.pi) := by linarith
  have h3 : 0 < 1 / ε := by positivity
  refine ⟨1 / (Real.arcsin y + k * (2 * Real.pi)),
    ⟨one_div_pos.2 (h3.trans h2), ?_⟩, ?_⟩
  · rw [one_div_lt (h3.trans h2) hε]; exact h2
  · rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin' hy]

/-- A path in the set would have a last moment `t₀` on the segment. Shortly
after it the path would take every height between `-1` and `1` again. -/
private theorem no_path {p q : ℝ × ℝ} (hp0 : p.1 = 0) (hq0 : 0 < q.1)
    (γ : Path p q) (hγ : ∀ t, γ t ∈ sineCurve) : False := by
  -- the last moment `t₀` at which the path is on the segment
  set Z : Set unitInterval := {t | (γ t).1 = 0} with hZ
  have hZc : IsCompact Z :=
    (isClosed_eq (by fun_prop) continuous_const).isCompact
  obtain ⟨t₀, ht₀, hmax⟩ := hZc.exists_isMaxOn ⟨0, by simp [hZ, hp0]⟩
    continuous_id.continuousOn
  have hlt : t₀ < 1 := by
    refine lt_of_le_of_ne unitInterval.le_one' fun h1 => ?_
    have h2 : (γ t₀).1 = 0 := ht₀
    rw [h1, γ.target] at h2
    exact hq0.ne' h2
  -- shortly after `t₀` the height has changed by less than `1`
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuous_iff.1
    (by fun_prop : Continuous fun t => (γ t).2) t₀ 1 one_pos
  obtain ⟨t₁, h01, h1δ⟩ : ∃ t₁ : unitInterval, t₀ < t₁ ∧
      dist t₁ t₀ < δ := by
    have hlt' : (t₀ : ℝ) < 1 := hlt
    obtain ⟨s, hs0, hs1⟩ := exists_between (lt_min hlt'
      (lt_add_of_pos_right (t₀ : ℝ) hδ))
    have hs := lt_min_iff.1 hs1
    refine ⟨⟨s, t₀.2.1.trans hs0.le, hs.1.le⟩, hs0, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by simpa using hs0)]
    simp only; linarith [hs.2]
  have hpos : 0 < (γ t₁).1 := by
    rcases hγ t₁ with h2 | h2
    · exact h2.1
    · exact absurd (hmax h2.1) (not_le.2 h01)
  -- in between it has every height in `[-1, 1]`
  have hall : ∀ y ∈ Icc (-1 : ℝ) 1, |y - (γ t₀).2| < 1 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := sine_values hy hpos
    obtain ⟨t, ht, htx⟩ := (isPreconnected_Icc (a := t₀) (b := t₁)
      ).intermediate_value (left_mem_Icc.2 h01.le) (right_mem_Icc.2 h01.le)
      (by fun_prop : Continuous fun t => (γ t).1).continuousOn
      (show x ∈ Icc (γ t₀).1 (γ t₁).1 from
        ⟨by rw [show (γ t₀).1 = 0 from ht₀]; exact hx.1.le, hx.2.le⟩)
    have h3 : (γ t).2 = y := by
      rcases hγ t with h2 | h2
      · rw [h2.2, ← hxy]; exact congrArg _ (congrArg _ htx)
      · exact absurd (htx.symm.trans h2.1) hx.1.ne'
    have h4 : dist t t₀ < δ := by
      refine lt_of_le_of_lt ?_ h1δ
      have h5 : (t₀ : ℝ) ≤ t := ht.1
      have h6 : (t : ℝ) ≤ t₁ := ht.2
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have h5 := hnear t h4
    rwa [Real.dist_eq, h3] at h5
  have h1 := abs_lt.1 (hall 1 (by norm_num))
  have h2 := abs_lt.1 (hall (-1) (by norm_num))
  linarith [h1.2, h2.1]

/-- **Connected, but not path connected**: the graph of `sin (1/x)`, `x > 0`,
together with the segment from `(0, -1)` to `(0, 1)`. No path in this set
leads from a point `p` of the segment to a point `q` of the graph. -/
theorem sine_curve : IsConnected sineCurve ∧
    (∀ p ∈ sineCurve, ∀ q ∈ sineCurve, p.1 = 0 → 0 < q.1 →
      ¬ JoinedIn sineCurve p q) ∧ ¬ IsPathConnected sineCurve := by
  have key : ∀ p ∈ sineCurve, ∀ q ∈ sineCurve, p.1 = 0 → 0 < q.1 →
      ¬ JoinedIn sineCurve p q := by
    rintro p - q - hp0 hq0 ⟨γ, hγ⟩
    exact no_path hp0 hq0 γ hγ
  refine ⟨?_, key, fun h => key (0, 0) (Or.inr ⟨rfl, by norm_num⟩)
    (1, Real.sin (1 / 1)) (Or.inl ⟨one_pos, rfl⟩) rfl one_pos
    (h.joinedIn _ (Or.inr ⟨rfl, by norm_num⟩) _ (Or.inl ⟨one_pos, rfl⟩))⟩
  set S : Set (ℝ × ℝ) := (fun x : ℝ => (x, Real.sin (1 / x))) '' Ioi 0
    with hS
  have h1 : IsPreconnected S := by
    refine isPreconnected_Ioi.image _ (ContinuousOn.prodMk
      continuousOn_id (Real.continuous_sin.comp_continuousOn ?_))
    exact continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx
  have h2 : S ⊆ sineCurve := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨hx, rfl⟩
  refine ⟨⟨(0, 0), Or.inr ⟨rfl, by norm_num⟩⟩, h1.subset_closure h2 ?_⟩
  rintro ⟨a, b⟩ (h | h)
  · exact subset_closure ⟨a, h.1, Prod.ext rfl h.2.symm⟩
  · obtain ⟨rfl, hb⟩ : a = 0 ∧ b ∈ Icc (-1 : ℝ) 1 := h
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hxb⟩ := sine_values hb hε
    refine ⟨(x, b), ⟨x, hx.1, Prod.ext rfl hxb⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos hx.1]
    exact max_lt hx.2 hε

/-! ## All norms on `ℝⁿ` are equivalent -/

/-- **The constants between the three norms of `ℝⁿ`**:
`‖x‖_∞ ≤ ‖x‖₂ ≤ ‖x‖₁ ≤ √n ‖x‖₂ ≤ n ‖x‖_∞`. -/
theorem norm_chain {n : ℕ} (x : Fin n → ℝ) :
    normMax x ≤ norm2 x ∧ norm2 x ≤ norm1 x ∧
    norm1 x ≤ √n * norm2 x ∧ √n * norm2 x ≤ n * normMax x := by
  have h0 : ∀ i, |x i| ≤ normMax x := fun i => by
    rw [normMax_eq]; exact norm_le_pi_norm x i
  have hm : 0 ≤ normMax x := (three_norms n).2.2.1 x
  have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normMax_eq]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  · refine Real.sqrt_le_iff.2 ⟨(three_norms n).1.1 x, ?_⟩
    simp only [← sq_abs (x _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  · rw [norm2, ← Real.sqrt_mul (Nat.cast_nonneg n)]
    refine Real.le_sqrt_of_sq_le ?_
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => |x i|)
    simpa [norm1, sq_abs] using h
  · have h1 : norm2 x ≤ √n * normMax x := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, normMax x ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h0 i) 2
        _ = n * normMax x ^ 2 := by simp
    calc √n * norm2 x ≤ √n * (√n * normMax x) := by gcongr
      _ = n * normMax x := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- **None of the constants can be improved** (`n ≥ 1`): for `(1, 0, …, 0)`
all three norms are `1`, and for `(1, 1, …, 1)` they are `1`, `√n`, `n`. -/
theorem best_constants (n : ℕ) [NeZero n] :
    (normMax (Pi.single (0 : Fin n) (1 : ℝ)) = 1 ∧
      norm2 (Pi.single (0 : Fin n) (1 : ℝ)) = 1 ∧
      norm1 (Pi.single (0 : Fin n) (1 : ℝ)) = 1) ∧
    normMax (fun _ : Fin n => (1 : ℝ)) = 1 ∧
    norm2 (fun _ : Fin n => (1 : ℝ)) = √n ∧
    norm1 (fun _ : Fin n => (1 : ℝ)) = n := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [normMax_eq, Pi.norm_single, norm_one]
  · rw [norm2, Finset.sum_eq_single (0 : Fin n)] <;> simp +contextual
  · rw [norm1, Finset.sum_eq_single (0 : Fin n)] <;> simp +contextual
  · simp [normMax]
  · simp [norm2]
  · simp [norm1]

/-- **In the plane** the chain is
`‖x‖_∞ ≤ ‖x‖₂ ≤ ‖x‖₁ ≤ √2 ‖x‖₂ ≤ 2 ‖x‖_∞`; for `x = (3, -4)` it reads
`4 ≤ 5 ≤ 7 ≤ 7.07… ≤ 8`. -/
theorem plane_constants :
    (∀ x : Fin 2 → ℝ, normMax x ≤ norm2 x ∧ norm2 x ≤ norm1 x ∧
      norm1 x ≤ √2 * norm2 x ∧ √2 * norm2 x ≤ 2 * normMax x) ∧
    normMax ![3, -4] = 4 ∧ norm2 ![3, -4] = 5 ∧ norm1 ![3, -4] = 7 ∧
    7.07 < √2 * 5 ∧ √2 * 5 < 7.08 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  refine ⟨fun x => by simpa using norm_chain x, ?_, ?_, ?_, by nlinarith,
    by nlinarith⟩
  · refine le_antisymm (ciSup_le fun i => by fin_cases i <;> norm_num) ?_
    simpa using (normMax_is_max (![3, -4] : Fin 2 → ℝ)).1 1
  · rw [norm2, Fin.sum_univ_two,
      show ((![3, -4] : Fin 2 → ℝ) 0 ^ 2 + (![3, -4] : Fin 2 → ℝ) 1 ^ 2) =
        5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [norm1, Fin.sum_univ_two]; norm_num

/-- The point `P = (0.6, 0.8)` of the figure has the norms `1.4`, `1` and
`0.8`. -/
theorem three_values : norm1 ![0.6, 0.8] = 1.4 ∧ norm2 ![0.6, 0.8] = 1 ∧
    normMax ![0.6, 0.8] = 0.8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm1, Fin.sum_univ_two]; norm_num
  · rw [norm2, Fin.sum_univ_two, Real.sqrt_eq_one]; norm_num
  · obtain ⟨h, i, hi⟩ := normMax_is_max (![0.6, 0.8] : Fin 2 → ℝ)
    have h1 := h 1
    rw [hi] at h1 ⊢
    fin_cases i
    · norm_num at h1
    · norm_num

/-- The first half of the proof: every norm `N` on `ℝⁿ` satisfies
`N(x) ≤ C ‖x‖₂` with `C = √(∑ N(eₖ)²)`, by the inequality of Cauchy and
Schwarz; and so `N` is continuous. -/
theorem norm_is_continuous {n : ℕ} {N : (Fin n → ℝ) → ℝ} (hN : IsNorm N) :
    (∀ x, N x ≤ √(∑ k, N (Pi.single k 1) ^ 2) * norm2 x) ∧ Continuous N := by
  have h1 : ∀ x, N x ≤ ∑ k, |x k| * N (Pi.single k 1) := by
    intro x
    have h2 : ∀ (s : Finset (Fin n)) (v : Fin n → (Fin n → ℝ)),
        N (∑ k ∈ s, v k) ≤ ∑ k ∈ s, N (v k) := by
      intro s v
      induction s using Finset.cons_induction with
      | empty => simp [(hN.2.1 0).2 rfl]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (hN.2.2.2 _ _).trans (by gcongr)
    calc N x = N (∑ k, x k • Pi.single k (1 : ℝ)) := by
          congr 1
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
      _ ≤ ∑ k, N (x k • Pi.single k (1 : ℝ)) := h2 _ _
      _ = ∑ k, |x k| * N (Pi.single k 1) :=
          Finset.sum_congr rfl fun k _ => hN.2.2.1 _ _
  have h3 : ∀ x, N x ≤ √(∑ k, N (Pi.single k 1) ^ 2) * norm2 x := by
    intro x
    refine (h1 x).trans ?_
    have h4 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => |x k|)
      (fun k => N (Pi.single k 1))
    simp only [sq_abs] at h4
    rw [mul_comm]
    exact h4
  refine ⟨h3, ?_⟩
  -- `|N x - N y| ≤ N (x - y)`
  have hlip : ∀ x y, |N x - N y| ≤ N (x - y) := by
    intro x y
    have a1 := hN.2.2.2 (x - y) y
    have a2 := hN.2.2.2 (y - x) x
    have a3 := (norm_gives_metric hN).2.2.1 x y
    simp only at a3
    rw [sub_add_cancel] at a1 a2
    rw [abs_le]; constructor <;> linarith
  set C := √(∑ k, N (Pi.single k 1) ^ 2)
  have hc : Continuous fun p : Fin n → ℝ => C * norm2 p := by
    unfold norm2; fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun y => norm_nonneg _)
    (fun y => (hlip y x).trans (h3 (y - x))) ?_
  have h5 := (hc.comp (continuous_id.sub continuous_const)).tendsto
    (f := fun y : Fin n → ℝ => C * norm2 (y - x)) x
  simpa [norm2] using h5

/-- **All norms on `ℝⁿ` are equivalent**: for any two norms `N`, `M` there
are positive constants with `c N(x) ≤ M(x) ≤ C N(x)` for all `x`. -/
theorem norms_equivalent {n : ℕ} {N M : (Fin n → ℝ) → ℝ} (hN : IsNorm N)
    (hM : IsNorm M) :
    ∃ c > 0, ∃ C > 0, ∀ x, c * N x ≤ M x ∧ M x ≤ C * N x := by
  -- every norm is at least `a ‖x‖₂` with some `a > 0`
  have low : ∀ {N : (Fin n → ℝ) → ℝ}, IsNorm N →
      ∃ a > 0, ∀ x, a * norm2 x ≤ N x := by
    intro N hN
    have h2 := (three_norms n).2.1
    have hK : IsCompact {x : Fin n → ℝ | norm2 x = 1} := by
      have hc := (norm_is_continuous h2).2
      refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
        (isClosed_eq hc continuous_const) fun x hx => ?_
      rw [mem_closedBall_zero_iff, ← normMax_eq]
      exact (norm_chain x).1.trans (le_of_eq hx)
    obtain ⟨a, ha, h⟩ := positive_minimum hK
      (norm_is_continuous hN).2.continuousOn fun x hx => by
        refine lt_of_le_of_ne (hN.1 x) fun h0 => ?_
        have h3 := (hN.2.1 x).1 h0.symm
        have h4 : norm2 x = 1 := hx
        rw [(h2.2.1 x).2 h3] at h4
        exact zero_ne_one h4
    refine ⟨a, ha, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [(h2.2.1 0).2 rfl, mul_zero]; exact hN.1 0
    · have hpos : 0 < norm2 x :=
        lt_of_le_of_ne (h2.1 x) fun h0 => hx ((h2.2.1 x).1 h0.symm)
      have h5 := h ((norm2 x)⁻¹ • x) (by
        change norm2 _ = 1
        rw [h2.2.2.1, abs_of_pos (inv_pos.2 hpos),
          inv_mul_cancel₀ hpos.ne'])
      rw [hN.2.2.1, abs_of_pos (inv_pos.2 hpos)] at h5
      calc a * norm2 x ≤ (norm2 x)⁻¹ * N x * norm2 x := by gcongr
        _ = N x := by field_simp
  have up : ∀ {N : (Fin n → ℝ) → ℝ}, IsNorm N →
      ∃ b > 0, ∀ x, N x ≤ b * norm2 x := by
    intro N hN
    refine ⟨√(∑ k, N (Pi.single k 1) ^ 2) + 1, by positivity, fun x => ?_⟩
    have h1 := (norm_is_continuous hN).1 x
    have h2 := (three_norms n).2.1.1 x
    nlinarith
  obtain ⟨a, ha, h1⟩ := low hN
  obtain ⟨b, hb, h2⟩ := up hN
  obtain ⟨a', ha', h3⟩ := low hM
  obtain ⟨b', hb', h4⟩ := up hM
  refine ⟨a' / b, by positivity, b' / a, by positivity, fun x => ⟨?_, ?_⟩⟩
  · calc a' / b * N x ≤ a' / b * (b * norm2 x) := by gcongr; exact h2 x
      _ = a' * norm2 x := by field_simp
      _ ≤ M x := h3 x
  · calc M x ≤ b' * norm2 x := h4 x
      _ = b' / a * (a * norm2 x) := by field_simp
      _ ≤ b' / a * N x := by gcongr; exact h1 x

/-- So all norms on `ℝⁿ` have the same convergent sequences, with the same
limits. -/
theorem same_limits {n : ℕ} {N M : (Fin n → ℝ) → ℝ} (hN : IsNorm N)
    (hM : IsNorm M) (u : ℕ → Fin n → ℝ) (p : Fin n → ℝ) :
    Tendsto (fun k => N (u k - p)) atTop (𝓝 0) ↔
      Tendsto (fun k => M (u k - p)) atTop (𝓝 0) := by
  have key : ∀ {N M : (Fin n → ℝ) → ℝ}, IsNorm N → IsNorm M →
      Tendsto (fun k => N (u k - p)) atTop (𝓝 0) →
      Tendsto (fun k => M (u k - p)) atTop (𝓝 0) := by
    intro N M hN hM h
    obtain ⟨_, _, C, _, hC⟩ := norms_equivalent hN hM
    refine squeeze_zero (fun k => hM.1 _) (fun k => (hC _).2) ?_
    simpa using h.const_mul C
  exact ⟨key hN hM, key hM hN⟩

/-- And they have the same open sets: a set that contains with each point a
ball of one norm contains with each point a ball of the other. -/
theorem same_open_sets {n : ℕ} {N M : (Fin n → ℝ) → ℝ} (hN : IsNorm N)
    (hM : IsNorm M) (U : Set (Fin n → ℝ)) :
    (∀ x ∈ U, ∃ r > 0, ∀ y, N (y - x) < r → y ∈ U) ↔
      ∀ x ∈ U, ∃ r > 0, ∀ y, M (y - x) < r → y ∈ U := by
  obtain ⟨c, hc, C, hC, h⟩ := norms_equivalent hN hM
  constructor
  · intro hU x hx
    obtain ⟨r, hr, h1⟩ := hU x hx
    refine ⟨c * r, by positivity, fun y hy => h1 y ?_⟩
    have h2 := (h (y - x)).1.trans_lt hy
    exact lt_of_mul_lt_mul_left h2 hc.le
  · intro hU x hx
    obtain ⟨r, hr, h1⟩ := hU x hx
    refine ⟨r / C, by positivity, fun y hy => h1 y ?_⟩
    refine (h (y - x)).2.trans_lt ?_
    rwa [lt_div_iff₀ hC, mul_comm] at hy

/-- The integral of the absolute value is a norm on the vector space of the
continuous functions on `[0, 1]`. (`projIcc` continues such a function by its
values at the ends; the integral sees only `[0, 1]`.) -/
theorem integral_norm : IsNorm fun f : C(Icc (0 : ℝ) 1, ℝ) =>
    ∫ t in (0 : ℝ)..1, |f (projIcc 0 1 zero_le_one t)| := by
  have hc : ∀ f : C(Icc (0 : ℝ) 1, ℝ),
      Continuous fun t : ℝ => |f (projIcc 0 1 zero_le_one t)| := fun f =>
    (f.continuous.comp continuous_projIcc).abs
  have hi : ∀ f : C(Icc (0 : ℝ) 1, ℝ), IntervalIntegrable
      (fun t : ℝ => |f (projIcc 0 1 zero_le_one t)|) MeasureTheory.volume
      0 1 := fun f => (hc f).intervalIntegrable _ _
  refine ⟨fun f => ?_, fun f => ⟨fun h => ?_, fun h => by simp [h]⟩,
    fun c f => ?_, fun f g => ?_⟩
  · exact intervalIntegral.integral_nonneg zero_le_one fun t _ => abs_nonneg _
  · by_contra hne
    obtain ⟨s, hs⟩ : ∃ s, f s ≠ 0 := by
      by_contra h0
      exact hne (ContinuousMap.ext fun s => by_contra fun hs => h0 ⟨s, hs⟩)
    have h1 := intervalIntegral.integral_pos (zero_lt_one' ℝ)
      (hc f).continuousOn (fun t _ => abs_nonneg _)
      ⟨s, s.2, by rw [projIcc_val]; exact abs_pos.2 hs⟩
    exact h1.ne' h
  · simp only [smul_apply, smul_eq_mul, abs_mul]
    exact intervalIntegral.integral_const_mul _ _
  · rw [← intervalIntegral.integral_add (hi f) (hi g)]
    exact intervalIntegral.integral_mono_on zero_le_one (hi (f + g))
      ((hi f).add (hi g)) fun t _ => abs_add_le _ _

/-- **For functions two norms can disagree**: on `[0, 1]` the powers `xⁿ`
have the largest value `1` and the integral `1/(n + 1)`. So no constant `C`
bounds the largest value of `|f|` by `C` times its integral. -/
theorem norms_disagree :
    (∀ n : ℕ, IsGreatest ((fun x : ℝ => |x ^ n|) '' Icc 0 1) 1 ∧
      ∫ x in (0 : ℝ)..1, |x ^ n| = 1 / ((n : ℝ) + 1)) ∧
    ¬ ∃ C : ℝ, ∀ f : ℝ → ℝ, Continuous f →
      ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C * ∫ t in (0 : ℝ)..1, |f t| := by
  have h1 : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..1, |x ^ n| = 1 / ((n : ℝ) + 1) := by
    intro n
    have h : ∫ x in (0 : ℝ)..1, |x ^ n| = ∫ x in (0 : ℝ)..1, x ^ n := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact abs_of_nonneg (pow_nonneg hx.1 n)
    rw [h, integral_pow]; simp
  refine ⟨fun n => ⟨⟨⟨1, by norm_num, by simp⟩, ?_⟩, h1 n⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only
    rw [abs_of_nonneg (pow_nonneg hx.1 n)]
    exact pow_le_one₀ hx.1 hx.2
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h2 := hC (fun x => x ^ n) (by fun_prop) 1 (by norm_num)
    rw [h1, one_pow, abs_one, mul_one_div, le_div_iff₀ (by positivity)] at h2
    linarith

/-! ## The exercises -/

/-- Exercise: the points with the same city-block distance from `(0, 0)` and
from `(2, 2)` are the segment from `(0, 2)` to `(2, 0)` and two whole
quarters of the plane. With Euclid's distance they are the line
`x + y = 2`. -/
theorem ex_bisector (x y : ℝ) :
    (|x| + |y| = |x - 2| + |y - 2| ↔ (0 ≤ x ∧ x ≤ 2 ∧ x + y = 2) ∨
      (x ≤ 0 ∧ 2 ≤ y) ∨ (2 ≤ x ∧ y ≤ 0)) ∧
    (√(x ^ 2 + y ^ 2) = √((x - 2) ^ 2 + (y - 2) ^ 2) ↔ x + y = 2) := by
  constructor
  · constructor
    · intro h
      rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases abs_cases (x - 2) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      rcases abs_cases (y - 2) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
      rw [h1, h2, h3, h4] at h <;>
      first
        | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
        | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ y),
          abs_of_nonpos (by linarith : x - 2 ≤ 0),
          abs_of_nonpos (by linarith : y - 2 ≤ 0)]
        linarith
      · rw [abs_of_nonpos h1, abs_of_nonneg (by linarith : 0 ≤ y),
          abs_of_nonpos (by linarith : x - 2 ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ y - 2)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonpos h2,
          abs_of_nonneg (by linarith : 0 ≤ x - 2),
          abs_of_nonpos (by linarith : y - 2 ≤ 0)]
        linarith
  · rw [Real.sqrt_inj (by positivity) (by positivity)]
    constructor <;> intro h <;> nlinarith

/-- Exercise: `T x = 1 + 1/x` carries `[3/2, 2]` into itself and shrinks the
distances by `4/9`; its fixed point is the golden ratio, its iterates from
`2` are the quotients of Fibonacci numbers `2/1, 3/2, 5/3, 8/5, …`, and
Banach's bound falls below `10⁻³` at `n = 9`. -/
theorem ex_golden :
    (∀ x ∈ Icc (3 / 2 : ℝ) 2, 1 + 1 / x ∈ Icc (3 / 2 : ℝ) 2) ∧
    (∀ x ∈ Icc (3 / 2 : ℝ) 2, ∀ y ∈ Icc (3 / 2 : ℝ) 2,
      |(1 + 1 / x) - (1 + 1 / y)| ≤ 4 / 9 * |x - y|) ∧
    1 + 1 / Real.goldenRatio = Real.goldenRatio ∧
    (∀ n : ℕ, (fun x : ℝ => 1 + 1 / x)^[n] 2 =
      (Nat.fib (n + 3) : ℝ) / Nat.fib (n + 2)) ∧
    (4 / 9 : ℝ) ^ 9 / (1 - 4 / 9) * |2 - 3 / 2| < 1 / 1000 ∧
    1 / 1000 < (4 / 9 : ℝ) ^ 8 / (1 - 4 / 9) * |2 - 3 / 2| := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, ?_, fun n => ?_, ?_, ?_⟩
  · have h0 : 0 < x := by linarith [hx.1]
    constructor
    · have : 1 / 2 ≤ 1 / x := one_div_le_one_div_of_le h0 hx.2
      linarith
    · have : 1 / x ≤ 1 := by rw [div_le_one h0]; linarith [hx.1]
      linarith
  · have h1 : 0 < x := by linarith [hx.1]
    have h2 : 0 < y := by linarith [hy.1]
    have e : (1 + 1 / x) - (1 + 1 / y) = -(1 / (x * y)) * (x - y) := by
      field_simp; ring
    have h3 : 9 / 4 ≤ x * y := by nlinarith [hx.1, hy.1]
    have h4 : 1 / (x * y) ≤ 4 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (x * y))]
    gcongr
  · have h2 := Real.goldenRatio_sq
    have h3 : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
      rw [div_eq_iff Real.goldenRatio_pos.ne']
      linear_combination -h2
    rw [h3]; ring
  · induction n with
    | zero => norm_num [Nat.fib]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, one_div_div]
      have h1 : (Nat.fib (n + 3) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.fib_pos.2 (by lia)).ne'
      have h2 : (Nat.fib (n + 1 + 3) : ℝ) =
          Nat.fib (n + 2) + Nat.fib (n + 3) := by
        exact_mod_cast Nat.fib_add_two (n := n + 2)
      rw [h2, show n + 1 + 2 = n + 3 by ring]
      field_simp
      ring
  · rw [abs_of_pos (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num

/-- The integral of a pair is taken in each coordinate. -/
private lemma integral_of_pair {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (x : ℝ) : ∫ t in (0 : ℝ)..x, (f t, g t) =
      (∫ t in (0 : ℝ)..x, f t, ∫ t in (0 : ℝ)..x, g t) := by
  have hf' : IntervalIntegrable f MeasureTheory.volume 0 x :=
    hf.intervalIntegrable 0 x
  have hg' : IntervalIntegrable g MeasureTheory.volume 0 x :=
    hg.intervalIntegrable 0 x
  simp only [intervalIntegral]
  rw [integral_pair hf'.1 hg'.1, integral_pair hf'.2 hg'.2]
  rfl

/-- Exercise: for the oscillator `y' = v`, `v' = -y` with `y(0) = 1` and
`v(0) = 0` the first four iterations of Picard are `(1, -x)`,
`(1 - x²/2, -x)`, `(1 - x²/2, -x + x³/6)` and
`(1 - x²/2 + x⁴/24, -x + x³/6)`; the solution is `(cos x, -sin x)`. -/
theorem ex_oscillator (u : ℕ → ℝ → ℝ × ℝ)
    (hu : u = picardIter (fun _ p => (p.2, -p.1)) 0 (1, 0)) (x : ℝ) :
    u 1 x = (1, -x) ∧ u 2 x = (1 - x ^ 2 / 2, -x) ∧
    u 3 x = (1 - x ^ 2 / 2, -x + x ^ 3 / 6) ∧
    u 4 x = (1 - x ^ 2 / 2 + x ^ 4 / 24, -x + x ^ 3 / 6) ∧
    HasDerivAt (fun t => (Real.cos t, -Real.sin t))
      (-Real.sin x, -Real.cos x) x := by
  have hF : ∀ n x, u (n + 1) x =
      (1, 0) + ∫ t in 0..x, ((u n t).2, -(u n t).1) := by
    intro n x; rw [hu]; rfl
  have i1 : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, -t = -(x ^ 2 / 2) := fun x => by
    rw [intervalIntegral.integral_neg, integral_id]; ring
  have i2 : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, -(1 - t ^ 2 / 2) =
      -x + x ^ 3 / 6 := fun x => by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_div, integral_pow]
    simp; ring
  have i3 : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, (-t + t ^ 3 / 6) =
      -(x ^ 2 / 2) + x ^ 4 / 24 := fun x => by
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), i1,
      intervalIntegral.integral_div, integral_pow]
    norm_num; ring
  have h0 : ∀ x, u 0 x = (1, 0) := fun x => by rw [hu]; rfl
  have h1 : ∀ x, u 1 x = (1, -x) := fun x => by
    rw [hF]; simp only [h0]
    rw [integral_of_pair (by fun_prop) (by fun_prop)]; simp
  have h2 : ∀ x, u 2 x = (1 - x ^ 2 / 2, -x) := fun x => by
    rw [hF]; simp only [h1]
    rw [integral_of_pair (by fun_prop) (by fun_prop), i1]
    ext <;> simp; ring
  have h3 : ∀ x, u 3 x = (1 - x ^ 2 / 2, -x + x ^ 3 / 6) := fun x => by
    rw [hF]; simp only [h2]
    rw [integral_of_pair (by fun_prop) (by fun_prop), i1, i2]
    ext <;> simp; ring
  refine ⟨h1 x, h2 x, h3 x, ?_,
    (Real.hasDerivAt_cos x).prodMk (Real.hasDerivAt_sin x).fun_neg⟩
  rw [hF]; simp only [h3]
  rw [integral_of_pair (by fun_prop) (by fun_prop), i2, i3]
  ext <;> simp; ring

/-- Exercise: the ellipse `x² + xy + y² = 1` is compact; the hyperbola
`xy = 1` and the parabola `y = x²` are closed and not bounded. -/
theorem ex_conics :
    IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1} ∧
    (∀ x y : ℝ, 2 * (x ^ 2 + x * y + y ^ 2) - (x ^ 2 + y ^ 2) =
      (x + y) ^ 2) ∧
    ¬ IsCompact {p : ℝ × ℝ | p.1 * p.2 = 1} ∧
    ¬ IsCompact {p : ℝ × ℝ | p.2 = p.1 ^ 2} := by
  refine ⟨?_, fun x y => by ring, fun h => ?_, fun h => ?_⟩
  · have hbox : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) :=
      isCompact_Icc.prod isCompact_Icc
    refine hbox.of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun p hp => ?_
    have h1 : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 := hp
    have h2 := sq_nonneg (p.1 + p.2)
    constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
      (h.image continuous_fst).isBounded
    have h1 := hR (|R| + 1) ⟨(|R| + 1, 1 / (|R| + 1)),
      mul_one_div_cancel (by positivity), rfl⟩
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (|R| + 1), le_abs_self R]
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
      (h.image continuous_fst).isBounded
    have h1 := hR (|R| + 1) ⟨(|R| + 1, (|R| + 1) ^ 2), rfl, rfl⟩
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (|R| + 1), le_abs_self R]

/-- Exercise: **no continuous numbering of the plane.** A continuous real
function on `ℝⁿ`, `n ≥ 2`, takes some value at two different points: the
value halfway between two of its values is taken at a point `p`, and once
more on the connected set `ℝⁿ` without `p`. -/
theorem ex_plane_to_line {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    ∃ p q, p ≠ q ∧ f p = f q := by
  by_contra hno
  push Not at hno
  have : Nonempty (Fin n) := ⟨⟨0, by lia⟩⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin n))
  wlog h : f a < f b generalizing a b
  · exact this b a hab.symm (lt_of_le_of_ne (not_lt.1 h) (hno b a hab.symm))
  obtain ⟨p, -, hp⟩ := (image_connected (Y := ℝ)
    (isPreconnected_univ (X := EuclideanSpace ℝ (Fin n)))).2 f
    hf.continuousOn a trivial b trivial ((f a + f b) / 2)
    ⟨by linarith, by linarith⟩
  have hpa : a ≠ p := fun h1 => by rw [← h1] at hp; linarith
  have hpb : b ≠ p := fun h1 => by rw [← h1] at hp; linarith
  obtain ⟨q, hq, hq'⟩ := (image_connected (Y := ℝ)
    (punctured_space.2 n hn p).isConnected.isPreconnected).2 f
    hf.continuousOn a hpa b hpb ((f a + f b) / 2)
    ⟨by linarith, by linarith⟩
  exact hno q p hq (hq'.trans hp.symm)

/-- Exercise: with the distance `|arctan x - arctan y|` the line has the
same open sets as usual, but it is not complete: `1, 2, 3, …` is a Cauchy
sequence without a limit. -/
theorem ex_arctan :
    IsMetric (fun x y : ℝ => |Real.arctan x - Real.arctan y|) ∧
    (∀ U : Set ℝ, IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y,
      |Real.arctan y - Real.arctan x| < r → y ∈ U) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      |Real.arctan (m : ℝ) - Real.arctan (n : ℝ)| < ε) ∧
    ¬ ∃ x : ℝ, Tendsto (fun n : ℕ => |Real.arctan (n : ℝ) - Real.arctan x|)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.arctan (n : ℝ)) atTop
      (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      tendsto_natCast_atTop_atTop
  refine ⟨⟨fun x y => abs_nonneg _, fun x y => ?_,
    fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩,
    fun U => ?_, ?_, ?_⟩
  · rw [abs_eq_zero, sub_eq_zero, Real.arctan_inj]
  · constructor
    · intro hU x hx
      have h1 : Real.tan ⁻¹' U ∩ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈
          𝓝 (Real.arctan x) := by
        refine Filter.inter_mem ?_ (Ioo_mem_nhds
          (Real.neg_pi_div_two_lt_arctan x) (Real.arctan_lt_pi_div_two x))
        refine (Real.continuousAt_tan.2 (Real.cos_arctan_pos x).ne'
          ).preimage_mem_nhds ?_
        rw [Real.tan_arctan]; exact hU.mem_nhds hx
      obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨r, hr, fun y hy => ?_⟩
      have h3 := (h2 (show Real.arctan y ∈ ball (Real.arctan x) r from hy)).1
      rwa [mem_preimage, Real.tan_arctan] at h3
    · intro h
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨r, hr, h1⟩ := h x hx
      have h2 : Real.arctan ⁻¹' ball (Real.arctan x) r ∈ 𝓝 x :=
        Real.continuous_arctan.continuousAt.preimage_mem_nhds
          (ball_mem_nhds _ hr)
      exact Filter.mem_of_superset h2 fun y hy => h1 y hy
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => by simpa [Real.dist_eq] using hN m hm n hn⟩
  · rintro ⟨x, hx⟩
    have h1 : Tendsto (fun n : ℕ => Real.arctan (n : ℝ)) atTop
        (𝓝 (Real.arctan x)) := by
      rw [tendsto_iff_dist_tendsto_zero]; simpa [Real.dist_eq] using hx
    exact (Real.arctan_lt_pi_div_two x).ne (tendsto_nhds_unique h1 hlim)

end IntroMetric
