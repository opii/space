/-
Real numbers, limits and continuity
(lesson `real_numbers_limits_continuity`).

* The least upper bound: the axiom, the infimum by a mirror, Archimedes, the
  uniqueness of the field `ℝ` (`reals_unique`), and the hole in the fractions
  (`rational_hole`).
* Sequences: the definition with `ε` and `n₀`, the rules, the squeeze,
  Bernoulli's inequality and `qⁿ`, Achilles and the tortoise, and five faces
  of one axiom, proved equivalent in every ordered field (`five_faces`).
* The inequality of the means: the identity for two numbers, the semicircle,
  the theorem for `n` numbers by smoothing (`means`), Pólya's line, and two
  uses: the nested intervals of `e` (`euler_between`) and of Heron's iteration
  (`heron_nested`, `heron_limit`).
* Functions: limit and continuity by `ε`, `δ` and by sequences, the limit of
  `sin x / x` from the areas of two triangles and a sector (`sector_between`),
  in radians and in degrees, the symbols `o`, `O`, `∼`.
* A closed interval: intermediate values by bisection (`bisection`), with the
  equation `cos x = x`, the largest and the smallest value and uniform
  continuity by a convergent subsequence (`no_escape`), and a counterexample
  for every hypothesis.
* The answers of the six exercises (`ex_…`).

`Tendsto x atTop (𝓝 a)` is the limit of a sequence, `Tendsto f (𝓝[D \ {a}] a)
(𝓝 L)` the limit at `a` of a function on `D`; `limit_definition` and
`function_limit_definition` write them out with `ε`.
-/
import Mathlib

namespace IntroLimits

open Filter Topology Set

/-! ## The least upper bound -/

/-- **The least upper bound in the words of the lesson.** `s = sup S` means:
no number of `S` is larger than `s`, and every smaller number `s - ε` is
exceeded by some number of `S`. -/
theorem sup_definition {S : Set ℝ} {s : ℝ} : IsLUB S s ↔
    (∀ x ∈ S, x ≤ s) ∧ ∀ ε > 0, ∃ x ∈ S, s - ε < x := by
  constructor
  · intro h
    refine ⟨fun x hx => h.1 hx, fun ε hε => ?_⟩
    obtain ⟨x, hx, h1, -⟩ := h.exists_between (sub_lt_self s hε)
    exact ⟨x, hx, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx, h3⟩ := h2 (s - u) (sub_pos.2 hlt)
    have h4 : x ≤ u := hu hx
    linarith

/-- **The axiom of the least upper bound**, a theorem about the real numbers
of Mathlib: a set that is not empty and has an upper bound has exactly one
least upper bound. -/
theorem sup_axiom {S : Set ℝ} (hne : S.Nonempty)
    (hb : ∃ M, ∀ x ∈ S, x ≤ M) : ∃! s, IsLUB S s := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨s, hs⟩ := Real.exists_isLUB hne ⟨M, hM⟩
  exact ⟨s, hs, fun t ht => ht.unique hs⟩

/-- **The greatest lower bound by the mirror `x ↦ -x`**: if `S` is not empty
and has a lower bound, then `-S` has a least upper bound `s`, and `-s` is the
greatest lower bound of `S`. -/
theorem inf_by_mirror {S : Set ℝ} (hne : S.Nonempty)
    (hb : ∃ m, ∀ x ∈ S, m ≤ x) :
    ∃ s, IsLUB ((fun x => -x) '' S) s ∧ IsGLB S (-s) := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨s, hs, -⟩ := sup_axiom (hne.image fun x => -x)
    ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm x hx)⟩
  refine ⟨s, hs, fun x hx => ?_, fun l hl => ?_⟩
  · have := hs.1 ⟨x, hx, rfl⟩
    simp only at this
    linarith
  · have : s ≤ -l := hs.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hl hx))
    linarith

/-- **Archimedes.** Every real number is exceeded by a natural number, and
below every positive number lies a fraction `1/n`. -/
theorem archimedes : (∀ x : ℝ, ∃ n : ℕ, x < n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < ε := by
  refine ⟨exists_nat_gt, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n + 1, n.succ_pos, by exact_mod_cast hn⟩

/-- Between two real numbers lies a fraction. -/
theorem fraction_between {a b : ℝ} (h : a < b) :
    ∃ q : ℚ, a < q ∧ (q : ℝ) < b :=
  exists_rat_btwn h

/-- **There is only one such field.** Let `F` be an ordered field in which
every set that is not empty and has an upper bound has a least one. Then
there is exactly one isomorphism of ordered fields from `F` to `ℝ`. -/
theorem reals_unique {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (h : ∀ S : Set F, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) :
    Nonempty (Unique (F ≃+*o ℝ)) := by
  have hA : Archimedean F := archimedean_iff_nat_lt.2 <| by
    by_contra! hc
    obtain ⟨x, hx⟩ := hc
    obtain ⟨s, hs⟩ := h (range fun n : ℕ => (n : F)) (range_nonempty _)
      ⟨x, by rintro _ ⟨n, rfl⟩; exact hx n⟩
    obtain ⟨_, ⟨n, rfl⟩, h1, -⟩ := hs.exists_between (sub_one_lt s)
    have h2 : ((n + 1 : ℕ) : F) ≤ s := hs.1 ⟨n + 1, rfl⟩
    push_cast at h2
    simp only at h1
    linarith
  let f : F →+*o ℝ :=
    ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ
  have hinj : Function.Injective f := f.toRingHom.injective
  have hmono : StrictMono f := f.monotone'.strictMono_of_injective hinj
  have hsurj : Function.Surjective f := by
    intro r
    have hrat : ∀ q : ℚ, f (q : F) = (q : ℝ) := fun q =>
      map_ratCast f.toRingHom q
    obtain ⟨q₁, hq₁⟩ := exists_rat_lt r
    obtain ⟨q₂, hq₂⟩ := exists_rat_gt r
    obtain ⟨s, hs⟩ := h {x | f x < r} ⟨q₁, by simpa [hrat] using hq₁⟩
      ⟨q₂, fun x hx => (hmono.lt_iff_lt.1 (by
        rw [hrat]; exact lt_trans hx hq₂)).le⟩
    refine ⟨s, le_antisymm ?_ ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      have h3 : s ≤ (q : F) := hs.2 fun x hx => (hmono.lt_iff_lt.1 (by
        rw [hrat]; exact lt_trans hx h1)).le
      have h4 := hmono.monotone h3
      rw [hrat] at h4
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      have h3 : (q : F) ≤ s := hs.1 (by
        change f (q : F) < r
        rw [hrat]; exact h2)
      have h4 := hmono.monotone h3
      rw [hrat] at h4
      linarith
  let e : F ≃+* ℝ := RingEquiv.ofBijective f.toRingHom ⟨hinj, hsurj⟩
  exact ⟨@uniqueOfSubsingleton _ _
    (⟨e, fun {a b} => hmono.le_iff_le⟩ : F ≃+*o ℝ)⟩

/-- No fraction has the square 2. -/
theorem no_fraction (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have h1 : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  have h2 : √2 = |(q : ℝ)| := by rw [← h1, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|q|, by rw [h2, Rat.cast_abs]⟩

/-- **The step of the lesson.** For `s > 0` put `s' = (2s + 2)/(s + 2)`. Then
`s' - s` has the sign of `2 - s²`, and `s'²` lies on the same side of `2` as
`s²`. -/
theorem hole_step {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {s : F} (hs : 0 < s) :
    (2 * s + 2) / (s + 2) - s = (2 - s ^ 2) / (s + 2) ∧
    ((2 * s + 2) / (s + 2)) ^ 2 - 2 = 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := by
  have h : s + 2 ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **The hole in the rational numbers.** The set of all fractions with
`x² < 2` is not empty and has an upper bound, but no fraction is its least
upper bound. -/
theorem rational_hole : {x : ℚ | x ^ 2 < 2}.Nonempty ∧
    (∀ x ∈ {x : ℚ | x ^ 2 < 2}, x ≤ 2) ∧
    ¬ ∃ s : ℚ, IsLUB {x : ℚ | x ^ 2 < 2} s := by
  refine ⟨⟨1, by norm_num⟩, fun x hx => ?_, ?_⟩
  · have h : x ^ 2 < 2 := hx
    nlinarith
  rintro ⟨s, hs⟩
  have h1 : 1 ≤ s := hs.1 (show (1 : ℚ) ^ 2 < 2 by norm_num)
  have h0 : 0 < s := by linarith
  obtain ⟨e1, e2⟩ := hole_step h0
  have hd : 0 < s + 2 := by linarith
  have hpos : 0 < (2 * s + 2) / (s + 2) := by positivity
  rcases lt_trichotomy (s ^ 2) 2 with h | h | h
  · have h3 : (2 * s + 2) / (s + 2) ≤ s := hs.1 (by
      change ((2 * s + 2) / (s + 2)) ^ 2 < 2
      have : 2 * (s ^ 2 - 2) / (s + 2) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith)
    have h4 : 0 < (2 - s ^ 2) / (s + 2) := div_pos (by linarith) hd
    linarith
  · exact no_fraction s h
  · have h3 : s ≤ (2 * s + 2) / (s + 2) := hs.2 fun x hx => by
      have hx' : x ^ 2 < 2 := hx
      have h4 : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 :=
        div_pos (by linarith) (by positivity)
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    have h4 : (2 - s ^ 2) / (s + 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hd
    linarith

/-- The first steps on both sides of the hole: from `1` the fractions `4/3`,
`7/5`, `24/17` with squares below `2`, from `2` the fractions `3/2`, `10/7`,
`17/12` with squares above `2`; the last squares are `1.993…` and
`2.006…`. -/
theorem hole_values : let g : ℚ → ℚ := fun s => (2 * s + 2) / (s + 2);
    (g 1 = 4 / 3 ∧ g (4 / 3) = 7 / 5 ∧ g (7 / 5) = 24 / 17 ∧
      1.993 < (24 / 17 : ℚ) ^ 2 ∧ (24 / 17 : ℚ) ^ 2 < 1.994) ∧
    g 2 = 3 / 2 ∧ g (3 / 2) = 10 / 7 ∧ g (10 / 7) = 17 / 12 ∧
      2.006 < (17 / 12 : ℚ) ^ 2 ∧ (17 / 12 : ℚ) ^ 2 < 2.007 := by
  norm_num

/-- In the real numbers the same set has the least upper bound `√2`. -/
theorem sqrt_two_is_sup : IsLUB {x : ℝ | x ^ 2 < 2} (√2) := by
  refine ⟨fun x hx => Real.le_sqrt_of_sq_le (le_of_lt hx), fun u hu => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (1 : ℝ) ≤ u := hu (show (1 : ℝ) ^ 2 < 2 by norm_num)
  obtain ⟨y, h2, h3⟩ := exists_between hlt
  have h4 : y ≤ u := hu ((Real.lt_sqrt (by linarith)).1 h3)
  linarith

/-! ## Sequences -/

/-- **The definition of the limit of a sequence.** -/
theorem limit_definition {x : ℕ → ℝ} {a : ℝ} : Tendsto x atTop (𝓝 a) ↔
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, |x n - a| < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq]

/-- A sequence has at most one limit. -/
theorem limit_unique {x : ℕ → ℝ} {a b : ℝ} (ha : Tendsto x atTop (𝓝 a))
    (hb : Tendsto x atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

/-- `1/n → 0`, and any `n₀ > 1/ε` serves. -/
theorem one_over_n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ (ε : ℝ) (n₀ : ℕ), 0 < ε → 1 / ε < n₀ →
      ∀ n ≥ n₀, |1 / (n : ℝ) - 0| < ε := by
  refine ⟨tendsto_one_div_atTop_nhds_zero_nat, fun ε n₀ hε h n hn => ?_⟩
  have h1 : (0 : ℝ) < n₀ := lt_trans (by positivity) h
  have h2 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < n := by linarith
  rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ h3]
  rw [div_lt_iff₀ hε] at h
  nlinarith

/-- **The rules.** Limits go through sums, products and quotients, the last
when the limit below is not zero. -/
theorem limit_rules {x y : ℕ → ℝ} {a b : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n + y n) atTop (𝓝 (a + b)) ∧
    Tendsto (fun n => x n * y n) atTop (𝓝 (a * b)) ∧
    (b ≠ 0 → Tendsto (fun n => x n / y n) atTop (𝓝 (a / b))) :=
  ⟨hx.add hy, hx.mul hy, fun hb => hx.div hy hb⟩

/-- **The inequality `≤` survives the limit.** -/
theorem limit_keeps_le {x y : ℕ → ℝ} {a b : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) {N : ℕ} (h : ∀ n ≥ N, x n ≤ y n) :
    a ≤ b :=
  le_of_tendsto_of_tendsto hx hy (eventually_atTop.2 ⟨N, h⟩)

/-- The strict inequality does not survive: `0 < 1/n` for every `n ≥ 1`, but
the limit is not larger than `0`. -/
theorem strict_not_kept : (∀ n : ℕ, 1 ≤ n → 0 < 1 / (n : ℝ)) ∧
    Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) ∧ ¬ (0 : ℝ) < 0 := by
  refine ⟨fun n hn => ?_, one_over_n.1, lt_irrefl _⟩
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- **The squeeze.** -/
theorem squeeze {x y z : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (hz : Tendsto z atTop (𝓝 a)) {N : ℕ}
    (h : ∀ n ≥ N, x n ≤ y n ∧ y n ≤ z n) : Tendsto y atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hz
    (eventually_atTop.2 ⟨N, fun n hn => (h n hn).1⟩)
    (eventually_atTop.2 ⟨N, fun n hn => (h n hn).2⟩)

/-- **Bernoulli's inequality.** -/
theorem bernoulli {h : ℝ} (hh : -1 ≤ h) (n : ℕ) : 1 + n * h ≤ (1 + h) ^ n :=
  one_add_mul_le_pow (by linarith) n

/-- **The geometric sequence.** `qⁿ → 0` for `|q| < 1`; for `q ≠ 0` the
reason is `|q|ⁿ ≤ 1/(1 + nh)` with `1 + h = 1/|q|`. -/
theorem geometric_sequence {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) ∧
    ∀ h : ℝ, 0 < h → 1 + h = 1 / |q| →
      ∀ n : ℕ, |q ^ n| ≤ 1 / (1 + n * h) := by
  refine ⟨tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq, fun h hh he n => ?_⟩
  have h1 : |q| = 1 / (1 + h) := by rw [he, one_div_one_div]
  have h2 : 1 + n * h ≤ (1 + h) ^ n := bernoulli (by linarith) n
  rw [abs_pow, h1, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) h2

/-- For `|q| > 1` the powers are unbounded: `|q|ⁿ ≥ 1 + n(|q| - 1)`. -/
theorem geometric_unbounded {q : ℝ} (hq : 1 < |q|) :
    (∀ n : ℕ, 1 + n * (|q| - 1) ≤ |q ^ n|) ∧
    ¬ ∃ M, ∀ n : ℕ, |q ^ n| ≤ M := by
  have h1 : ∀ n : ℕ, 1 + n * (|q| - 1) ≤ |q ^ n| := fun n => by
    have := bernoulli (h := |q| - 1) (by linarith) n
    rwa [add_sub_cancel, ← abs_pow] at this
  refine ⟨h1, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (|q| - 1))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h1 n
  have := hM n
  linarith

/-- Achilles after `n` stages: `x₀ = 0`, `xₙ₊₁ = 100 + xₙ/10`. -/
noncomputable def achilles : ℕ → ℝ
  | 0 => 0
  | n + 1 => 100 + achilles n / 10

/-- **Achilles and the tortoise.** The stages end at `100, 110, 111, …`
metres, `xₙ = (1000/9)(1 - 10⁻ⁿ)`, the limit is `1000/9`, the solution of
`x = 100 + x/10`, and the distance to it is under a millimetre exactly from
the sixth stage on. -/
theorem achilles_limit : achilles 1 = 100 ∧ achilles 2 = 110 ∧
    achilles 3 = 111 ∧
    (∀ n, achilles n = 1000 / 9 * (1 - (1 / 10) ^ n)) ∧
    Tendsto achilles atTop (𝓝 (1000 / 9)) ∧
    (∀ x : ℝ, x = 100 + x / 10 ↔ x = 1000 / 9) ∧
    ∀ n, |achilles n - 1000 / 9| < 1 / 1000 ↔ 6 ≤ n := by
  have hf : ∀ n, achilles n = 1000 / 9 * (1 - (1 / 10) ^ n) := by
    intro n
    induction n with
    | zero => simp [achilles]
    | succ n ih => rw [achilles, ih, pow_succ]; ring
  have hd : ∀ n, |achilles n - 1000 / 9| = 1000 / 9 * (1 / 10) ^ n := by
    intro n
    rw [hf, show 1000 / 9 * (1 - (1 / 10 : ℝ) ^ n) - 1000 / 9 =
      -(1000 / 9 * (1 / 10) ^ n) by ring, abs_neg, abs_of_pos (by positivity)]
  refine ⟨by rw [hf]; norm_num, by rw [hf]; norm_num, by rw [hf]; norm_num,
    hf, ?_, fun x => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩,
    fun n => ?_⟩
  · have h1 := (geometric_sequence (q := 1 / 10)
      (by rw [abs_of_pos (by norm_num)]; norm_num)).1
    have h2 := (h1.const_sub 1).const_mul (1000 / 9)
    rw [sub_zero, mul_one] at h2
    exact h2.congr fun n => (hf n).symm
  · rw [hd]
    constructor
    · intro h
      by_contra hn
      rw [not_le] at hn
      have h1 : ((1 : ℝ) / 10) ^ 5 ≤ (1 / 10) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
      norm_num at h1
      linarith
    · intro hn
      have h1 : ((1 : ℝ) / 10) ^ n ≤ (1 / 10) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      norm_num at h1
      linarith

/-! ### The faces of the axiom -/

/-- **A bounded increasing sequence converges**, and its limit is the least
upper bound of its terms. -/
theorem monotone_converges {x : ℕ → ℝ} (hx : Monotone x)
    (hb : ∃ M, ∀ n, x n ≤ M) :
    ∃ a, IsLUB (range x) a ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨a, ha, -⟩ := sup_axiom (range_nonempty x)
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  exact ⟨a, ha, tendsto_atTop_isLUB hx ha⟩

/-- **Nested intervals.** Closed intervals, each inside the one before, have
a common point. If their lengths tend to `0`, there is exactly one, and both
ends tend to it. -/
theorem nested_intervals {a b : ℕ → ℝ} (ha : Monotone a) (hb : Antitone b)
    (hab : ∀ n, a n ≤ b n) : (∃ c, ∀ n, c ∈ Icc (a n) (b n)) ∧
    (Tendsto (fun n => b n - a n) atTop (𝓝 0) →
      ∃! c, (∀ n, c ∈ Icc (a n) (b n)) ∧ Tendsto a atTop (𝓝 c) ∧
        Tendsto b atTop (𝓝 c)) := by
  have hc : ∀ m n, a m ≤ b n := fun m n =>
    (ha (le_max_left m n)).trans ((hab _).trans (hb (le_max_right m n)))
  obtain ⟨c, h1, h2⟩ := monotone_converges ha ⟨b 0, fun n => hc n 0⟩
  have h3 : ∀ n, c ∈ Icc (a n) (b n) := fun n =>
    ⟨h1.1 ⟨n, rfl⟩, h1.2 (by rintro _ ⟨m, rfl⟩; exact hc m n)⟩
  refine ⟨⟨c, h3⟩, fun h => ⟨c, ⟨h3, h2, ?_⟩, fun d hd => ?_⟩⟩
  · have h4 := h.add h2
    simpa using h4
  · exact tendsto_nhds_unique hd.2.1 h2

/-- The ends must belong to the intervals: the open intervals `(0, 1/n)` are
nested and have no common point. -/
theorem open_intervals_miss :
    (∀ n : ℕ, Ioo (0 : ℝ) (1 / (n + 1 + 1)) ⊆ Ioo 0 (1 / (n + 1))) ∧
    ¬ ∃ c : ℝ, ∀ n : ℕ, c ∈ Ioo (0 : ℝ) (1 / (n + 1)) := by
  refine ⟨fun n x hx => ⟨hx.1, hx.2.trans_le ?_⟩, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hc 0).1
    exact lt_asymm hn (hc n).2

/-- **Bolzano and Weierstrass.** A bounded sequence has a convergent
subsequence. -/
theorem bolzano_weierstrass {x : ℕ → ℝ} (hb : ∃ M, ∀ n, |x n| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ a, Tendsto (fun k => x (φ k)) atTop (𝓝 a) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨a, -, φ, h1, h2⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_Icc (-M) M) fun n => abs_le.1 (hM n)
  exact ⟨φ, h1, a, h2⟩

/-- `(-1)ⁿ` is bounded and has no limit; the terms with even `n` tend to `1`
and those with odd `n` to `-1`. -/
theorem minus_one_powers : (∀ n : ℕ, |(-1 : ℝ) ^ n| ≤ 1) ∧
    (¬ ∃ a, Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 a)) ∧
    Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 (-1)) := by
  have h1 : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k)) atTop (𝓝 1) := by
    simp [pow_mul]
  have h2 : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1)) atTop
      (𝓝 (-1)) := by
    simp [pow_succ, pow_mul]
  refine ⟨fun n => by simp [abs_pow], ?_, h1, h2⟩
  rintro ⟨a, ha⟩
  have h3 := ha.comp (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))
  have h4 := (tendsto_add_atTop_iff_nat 1).2 ha
  have h5 := h4.comp (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))
  have h6 : a = 1 := tendsto_nhds_unique h3 h1
  have h7 : a = -1 := tendsto_nhds_unique h5 h2
  norm_num [h6] at h7

/-- **Cauchy's criterion.** A sequence converges exactly when its terms come
arbitrarily close to each other. -/
theorem cauchy_criterion {x : ℕ → ℝ} : (∃ a, Tendsto x atTop (𝓝 a)) ↔
    ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, |x m - x n| < ε := by
  have h : CauchySeq x ↔
      ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, |x m - x n| < ε := by
    simp only [Metric.cauchySeq_iff, Real.dist_eq]
  rw [← h]
  exact ⟨fun ⟨a, ha⟩ => ha.cauchySeq, cauchySeq_tendsto_of_complete⟩

/-- Small steps are not enough: `√(n+1) - √n → 0`, but `√n` passes every
bound and has no limit. -/
theorem steps_not_enough :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1) - √n) atTop (𝓝 0) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < √n) ∧
    ¬ ∃ a, Tendsto (fun n : ℕ => √(n : ℝ)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, fun M => (h1.eventually_gt_atTop M).exists, ?_⟩
  · refine squeeze (x := fun _ => 0) (z := fun n : ℕ => 1 / √(n : ℝ))
      tendsto_const_nhds ?_ (N := 1) fun n hn => ?_
    · exact tendsto_const_nhds.div_atTop h1
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
      have h3 : √(n : ℝ) ≤ √((n : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      refine ⟨sub_nonneg.2 h3, ?_⟩
      rw [le_div_iff₀ h2]
      nlinarith [Real.sq_sqrt hn'.le,
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n + 1)]
  · rintro ⟨a, ha⟩
    exact not_tendsto_nhds_of_tendsto_atTop h1 a ha

section Faces

variable {F : Type*} [Field F] [LinearOrder F]

/-- The definition of the limit, for a sequence in any ordered field. -/
def Lim (x : ℕ → F) (a : F) : Prop :=
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, |x n - a| < ε

variable [IsStrictOrderedRing F]

private lemma lim_unbounded {x : ℕ → F} (hx : ∀ n, x n + 1 ≤ x (n + 1))
    (a : F) : ¬ Lim x a := by
  intro h
  obtain ⟨n₀, hn⟩ := h (1 / 2) (by positivity)
  have h1 := abs_lt.1 (hn n₀ le_rfl)
  have h2 := abs_lt.1 (hn (n₀ + 1) (Nat.le_succ _))
  have h3 := hx n₀
  linarith [h1.1, h2.2]

private lemma sup_to_monotone
    (h : ∀ S : Set F, S.Nonempty → BddAbove S → ∃ s, IsLUB S s)
    (x : ℕ → F) (hx : Monotone x) (hb : ∃ M, ∀ n, x n ≤ M) :
    ∃ a, Lim x a := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨s, hs⟩ := h (range x) (range_nonempty x)
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  refine ⟨s, fun ε hε => ?_⟩
  obtain ⟨_, ⟨n₀, rfl⟩, h1, -⟩ := hs.exists_between (sub_lt_self s hε)
  refine ⟨n₀, fun n hn => abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [hx hn]
  · linarith [hs.1 ⟨n, rfl⟩]

private lemma monotone_to_archimedean
    (h : ∀ x : ℕ → F, Monotone x → (∃ M, ∀ n, x n ≤ M) → ∃ a, Lim x a) :
    Archimedean F := archimedean_iff_nat_lt.2 <| by
  by_contra! hc
  obtain ⟨M, hM⟩ := hc
  obtain ⟨a, ha⟩ := h (fun n => (n : F)) Nat.mono_cast ⟨M, hM⟩
  exact lim_unbounded (fun n => by push_cast; exact le_rfl) a ha

private lemma monotone_le_lim {x : ℕ → F} (hx : Monotone x) {a : F}
    (ha : Lim x a) (n : ℕ) : x n ≤ a := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n₀, hn⟩ := ha (x n - a) (sub_pos.2 hlt)
  have h1 := (abs_lt.1 (hn (max n n₀) (le_max_right _ _))).2
  linarith [hx (le_max_left n n₀)]

private lemma monotone_to_nested
    (h : ∀ x : ℕ → F, Monotone x → (∃ M, ∀ n, x n ≤ M) → ∃ a, Lim x a)
    (a b : ℕ → F) (ha : Monotone a) (hb : Antitone b)
    (hab : ∀ n, a n ≤ b n) : ∃ c, ∀ n, a n ≤ c ∧ c ≤ b n := by
  have hc : ∀ m n, a m ≤ b n := fun m n =>
    (ha (le_max_left m n)).trans ((hab _).trans (hb (le_max_right m n)))
  obtain ⟨c, h1⟩ := h a ha ⟨b 0, fun n => hc n 0⟩
  refine ⟨c, fun n => ⟨monotone_le_lim ha h1 n, ?_⟩⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n₀, hn⟩ := h1 (c - b n) (sub_pos.2 hlt)
  have h2 := (abs_lt.1 (hn n₀ le_rfl)).1
  linarith [hc n₀ n]

open Classical in
/-- One step of the bisection for a set `S`: the middle takes the place of
the right end if it is an upper bound of `S`, else of the left end. -/
private noncomputable def cut (S : Set F) (I : F × F) : F × F :=
  if (I.1 + I.2) / 2 ∈ upperBounds S then (I.1, (I.1 + I.2) / 2)
  else ((I.1 + I.2) / 2, I.2)

private lemma nested_to_sup [Archimedean F]
    (h : ∀ a b : ℕ → F, Monotone a → Antitone b → (∀ n, a n ≤ b n) →
      ∃ c, ∀ n, a n ≤ c ∧ c ≤ b n)
    (S : Set F) (hne : S.Nonempty) (hb : BddAbove S) : ∃ s, IsLUB S s := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨M, hM⟩ := hb
  set p : ℕ → F × F := fun n => (cut S)^[n] (x₀, M) with hp
  have hs : ∀ n, p (n + 1) = cut S (p n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, (p n).1 ≤ (p n).2 ∧ (p n).2 ∈ upperBounds S ∧
      (∃ x ∈ S, (p n).1 ≤ x) ∧ (p n).2 - (p n).1 = (M - x₀) / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨hM hx₀, hM, ⟨x₀, hx₀, le_rfl⟩, by simp [hp]⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [hs, cut]
      split_ifs with hm
      · refine ⟨?_, hm, h3, ?_⟩
        · simp only; linarith
        · simp only; rw [pow_succ, ← div_div, ← h4]; ring
      · refine ⟨?_, h2, ?_, ?_⟩
        · simp only; linarith
        · rw [mem_upperBounds] at hm
          push Not at hm
          obtain ⟨x, hx, h5⟩ := hm
          exact ⟨x, hx, h5.le⟩
        · simp only; rw [pow_succ, ← div_div, ← h4]; ring
  have step : ∀ n, (p n).1 ≤ (p (n + 1)).1 ∧ (p (n + 1)).2 ≤ (p n).2 := by
    intro n
    have h1 := (inv n).1
    rw [hs, cut]
    split_ifs
    · exact ⟨le_rfl, by simp only; linarith⟩
    · exact ⟨by simp only; linarith, le_rfl⟩
  obtain ⟨c, hc⟩ := h (fun n => (p n).1) (fun n => (p n).2)
    (monotone_nat_of_le_succ fun n => (step n).1)
    (antitone_nat_of_succ_le fun n => (step n).2) fun n => (inv n).1
  have small : ∀ d > 0, ∃ n, (p n).2 - (p n).1 < d := by
    intro d hd
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - x₀) / d)
    refine ⟨n, ?_⟩
    rw [(inv n).2.2.2, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at hn
    have h1 : (n : F) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    nlinarith
  refine ⟨c, fun x hx => ?_, fun u hu => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := small (x - c) (sub_pos.2 hlt)
    linarith [(hc n).1, (inv n).2.1 hx]
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := small (c - u) (sub_pos.2 hlt)
    obtain ⟨x, hx, h1⟩ := (inv n).2.2.1
    linarith [(hc n).2, hu hx]

private lemma monotone_to_subsequence
    (h : ∀ x : ℕ → F, Monotone x → (∃ M, ∀ n, x n ≤ M) → ∃ a, Lim x a)
    (x : ℕ → F) (hb : ∃ M, ∀ n, |x n| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Lim (fun k => x (φ k)) a := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) x
  · obtain ⟨a, ha⟩ := h (fun k => x (g k))
      (monotone_nat_of_le_succ fun n => (hg n (n + 1) n.lt_succ_self).le)
      ⟨M, fun n => (abs_le.1 (hM _)).2⟩
    exact ⟨g, g.strictMono, a, ha⟩
  · obtain ⟨a, ha⟩ := h (fun k => -x (g k))
      (monotone_nat_of_le_succ fun n =>
        neg_le_neg (not_lt.1 (hg n (n + 1) n.lt_succ_self)))
      ⟨M, fun n => by linarith [(abs_le.1 (hM (g n))).1]⟩
    refine ⟨g, g.strictMono, -a, fun ε hε => ?_⟩
    obtain ⟨n₀, hn⟩ := ha ε hε
    refine ⟨n₀, fun n hk => ?_⟩
    have h1 := hn n hk
    rwa [← abs_neg, show -(-x (g n) - a) = x (g n) - -a by ring] at h1

private lemma subsequence_to_archimedean
    (h : ∀ x : ℕ → F, (∃ M, ∀ n, |x n| ≤ M) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Lim (fun k => x (φ k)) a) :
    Archimedean F := archimedean_iff_nat_lt.2 <| by
  by_contra! hc
  obtain ⟨M, hM⟩ := hc
  obtain ⟨φ, h1, a, ha⟩ := h (fun n => (n : F))
    ⟨M, fun n => by rw [abs_of_nonneg n.cast_nonneg]; exact hM n⟩
  refine lim_unbounded (fun n => ?_) a ha
  exact_mod_cast h1 n.lt_succ_self

private lemma subsequence_to_cauchy
    (h : ∀ x : ℕ → F, (∃ M, ∀ n, |x n| ≤ M) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Lim (fun k => x (φ k)) a)
    (x : ℕ → F)
    (hx : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, |x m - x n| < ε) :
    ∃ a, Lim x a := by
  have hb : ∃ M, ∀ n, |x n| ≤ M := by
    obtain ⟨n₀, hn⟩ := hx 1 one_pos
    have h1 : ∀ k, ∃ M, ∀ n < k, |x n| ≤ M := by
      intro k
      induction k with
      | zero => exact ⟨0, fun n hn => absurd hn n.not_lt_zero⟩
      | succ k ih =>
        obtain ⟨M, hM⟩ := ih
        refine ⟨max M |x k|, fun n hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h2 | rfl
        · exact (hM n h2).trans (le_max_left _ _)
        · exact le_max_right _ _
    obtain ⟨M, hM⟩ := h1 n₀
    refine ⟨max M (|x n₀| + 1), fun n => ?_⟩
    rcases lt_or_ge n n₀ with h2 | h2
    · exact (hM n h2).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h3 := hn n h2 n₀ le_rfl
      have h4 := abs_sub_abs_le_abs_sub (x n) (x n₀)
      linarith
  obtain ⟨φ, hφ, a, ha⟩ := h x hb
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨n₁, h1⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨n₂, h2⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨n₁, fun n hn => ?_⟩
  have h3 := h1 n hn (φ (max n₁ n₂))
    ((le_max_left n₁ n₂).trans (hφ.id_le _))
  have h4 := h2 (max n₁ n₂) (le_max_right _ _)
  have h5 := abs_sub_le (x n) (x (φ (max n₁ n₂))) a
  linarith

private lemma cauchy_to_monotone [Archimedean F]
    (h : ∀ x : ℕ → F,
      (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, |x m - x n| < ε) → ∃ a, Lim x a)
    (x : ℕ → F) (hx : Monotone x) (hb : ∃ M, ∀ n, x n ≤ M) :
    ∃ a, Lim x a := by
  obtain ⟨M, hM⟩ := hb
  refine h x ?_
  by_contra! hc
  obtain ⟨ε, hε, h1⟩ := hc
  have h2 : ∀ n₀, ∃ m, x n₀ + ε ≤ x m := by
    intro n₀
    obtain ⟨m, hm, n, hn, h3⟩ := h1 n₀
    rcases le_abs.1 h3 with h4 | h4
    · exact ⟨m, by linarith [hx hn]⟩
    · exact ⟨n, by linarith [hx hm]⟩
  have h3 : ∀ k : ℕ, ∃ m, x 0 + k * ε ≤ x m := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := h2 m
      exact ⟨m', by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - x 0) / ε)
  rw [div_lt_iff₀ hε] at hk
  obtain ⟨m, hm⟩ := h3 k
  linarith [hM m]

/-- **Five faces of one axiom.** For an ordered field the following say the
same: (1) every set that is not empty and has an upper bound has a least one;
(2) every bounded increasing sequence converges; (3) Archimedes, and nested
closed intervals have a common point; (4) every bounded sequence has a
convergent subsequence; (5) Archimedes, and every sequence whose terms come
arbitrarily close to each other converges. -/
theorem five_faces : List.TFAE [
    ∀ S : Set F, S.Nonempty → BddAbove S → ∃ s, IsLUB S s,
    ∀ x : ℕ → F, Monotone x → (∃ M, ∀ n, x n ≤ M) → ∃ a, Lim x a,
    Archimedean F ∧ ∀ a b : ℕ → F, Monotone a → Antitone b →
      (∀ n, a n ≤ b n) → ∃ c, ∀ n, a n ≤ c ∧ c ≤ b n,
    ∀ x : ℕ → F, (∃ M, ∀ n, |x n| ≤ M) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Lim (fun k => x (φ k)) a,
    Archimedean F ∧ ∀ x : ℕ → F,
      (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, |x m - x n| < ε) →
        ∃ a, Lim x a] := by
  tfae_have 1 → 2 := sup_to_monotone
  tfae_have 2 → 3 := fun h =>
    ⟨monotone_to_archimedean h, monotone_to_nested h⟩
  tfae_have 3 → 1 := fun ⟨hA, h⟩ => nested_to_sup h
  tfae_have 2 → 4 := monotone_to_subsequence
  tfae_have 4 → 5 := fun h =>
    ⟨subsequence_to_archimedean h, subsequence_to_cauchy h⟩
  tfae_have 5 → 2 := fun ⟨hA, h⟩ => cauchy_to_monotone h
  tfae_finish

end Faces

/-! ## The inequality of the means -/

/-- **The identity**, for all real `a` and `b`, also of opposite signs. -/
theorem means_identity (a b : ℝ) :
    ((a + b) / 2) ^ 2 - a * b = ((a - b) / 2) ^ 2 := by
  ring

/-- **The inequality of the means for two numbers.** -/
theorem means_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  linarith [means_identity a b, sq_nonneg ((a - b) / 2)]

/-- **Equality** holds exactly for `a = b`. -/
theorem means_two_equality {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) = (a + b) / 2 ↔ a = b := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  constructor
  · intro h
    have h1 : ((a - b) / 2) ^ 2 = 0 := by
      rw [← means_identity a b]; linarith
    have h2 : (a - b) / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
    linarith
  · rintro rfl
    ring

/-- For all real `a`, `b`: `ab ≤ ((a+b)/2)²`, with equality only for
`a = b`. -/
theorem means_signed (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 ∧
    (a * b = ((a + b) / 2) ^ 2 ↔ a = b) := by
  refine ⟨by linarith [means_identity a b, sq_nonneg ((a - b) / 2)],
    fun h => ?_, by rintro rfl; ring⟩
  have h1 : ((a - b) / 2) ^ 2 = 0 := by rw [← means_identity a b]; linarith
  have h2 : (a - b) / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
  linarith

/-- **The semicircle.** Put the diameter from `(0, 0)` to `(a + b, 0)`. The
point of the semicircle above `(a, 0)` has the height `√(ab)`, the radius is
`(a+b)/2`, and the foot `(a, 0)` lies at the distance `|a - b|/2` from the
centre. -/
theorem semicircle {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    ((a - (a + b) / 2) ^ 2 + h ^ 2 = ((a + b) / 2) ^ 2 ↔ h = √(a * b)) ∧
    |a - (a + b) / 2| = |a - b| / 2 := by
  constructor
  · rw [eq_comm (a := h), Real.sqrt_eq_iff_mul_self_eq (by positivity) hh]
    constructor <;> intro h1 <;> nlinarith
  · rw [show a - (a + b) / 2 = (a - b) / 2 by ring, abs_div, abs_two]

/-- **The harmonic mean of two numbers** lies below the geometric one; in the
semicircle it is the projection of the half-chord on the radius to its upper
end, `h²/r`. -/
theorem harmonic_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 / (1 / a + 1 / b) ≤ √(a * b) ∧
    2 / (1 / a + 1 / b) = √(a * b) ^ 2 / ((a + b) / 2) := by
  have h0 : 2 / (1 / a + 1 / b) = a * b / ((a + b) / 2) := by
    field_simp
    ring
  have h1 : √(a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  refine ⟨?_, by rw [h0, h1]⟩
  rw [h0, div_le_iff₀ (by positivity)]
  nlinarith [means_two ha.le hb.le, Real.sqrt_nonneg (a * b)]

/-- **There and back**: the same way of the length `d` with the speeds `v` and
`w` has the harmonic mean of the two as its mean speed; for `40` and `60` it
is `48`. -/
theorem mean_speed {d v w : ℝ} (hd : 0 < d) (hv : 0 < v) (hw : 0 < w) :
    2 * d / (d / v + d / w) = 2 / (1 / v + 1 / w) ∧
    2 / ((1 : ℝ) / 40 + 1 / 60) = 48 := by
  constructor
  · field_simp
  · norm_num

/-- The figure: `a = 1`, `b = 4` have the means `2.5`, `2` and `1.6`, the foot
lies `1.5` from the centre, and `2.5² = 2² + 1.5²`. -/
theorem means_one_four : ((1 : ℝ) + 4) / 2 = 2.5 ∧ √((1 : ℝ) * 4) = 2 ∧
    2 / ((1 : ℝ) / 1 + 1 / 4) = 1.6 ∧ |(1 : ℝ) - (1 + 4) / 2| = 1.5 ∧
    (2.5 : ℝ) ^ 2 = 2 ^ 2 + 1.5 ^ 2 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [abs_of_neg (by norm_num)]
    norm_num

section Means

variable {n : ℕ}

open Finset in
/-- **One step of the smoothing.** Let `xᵢ < A < xⱼ` be two of the numbers.
Replace `xᵢ` by `A` and `xⱼ` by `xᵢ + xⱼ - A`. The sum stays, the product of
the two grows by `(A - xᵢ)(xⱼ - A) > 0`, and one more of the numbers is equal
to `A`. -/
theorem smoothing_step {x : Fin n → ℝ} {A : ℝ} {i j : Fin n} (hi : x i < A)
    (hj : A < x j) :
    let y := Function.update (Function.update x i A) j (x i + x j - A)
    ∑ k, y k = ∑ k, x k ∧
    y i * y j - x i * x j = (A - x i) * (x j - A) ∧
    0 < (A - x i) * (x j - A) ∧ (∀ k, k ≠ i → k ≠ j → y k = x k) ∧
    #{k | y k ≠ A} < #{k | x k ≠ A} := by
  have hij : i ≠ j := by rintro rfl; linarith
  intro y
  have yi : y i = A := by simp [y, hij]
  have yj : y j = x i + x j - A := by simp [y]
  have yk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k h1 h2 => by
    simp [y, h1, h2]
  refine ⟨?_, by rw [yi, yj]; ring,
    mul_pos (sub_pos.2 hi) (sub_pos.2 hj), yk, ?_⟩
  · have hs : ∀ z : Fin n → ℝ, ∑ k, z k =
        z i + (z j + ∑ k ∈ (univ.erase i).erase j, z k) := fun z => by
      rw [add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
        add_sum_erase _ _ (mem_univ i)]
    rw [hs y, hs x, yi, yj, sum_congr rfl fun k hk => yk k
      (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk)]
    ring
  · refine card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
    · rw [mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      by_cases h1 : k = i
      · exact absurd (h1 ▸ yi) hk.2
      · by_cases h2 : k = j
        · rw [h2]; exact hj.ne'
        · rw [← yk k h1 h2]; exact hk.2
    · have h1 : i ∈ ({k | x k ≠ A} : Finset (Fin n)) := by
        simpa using hi.ne
      exact (mem_filter.1 (h h1)).2 yi

open Finset in
private lemma smoothing {A : ℝ} : ∀ (m : ℕ) (x : Fin n → ℝ),
    (∀ k, 0 ≤ x k) → ∑ k, x k = n * A → #{k | x k ≠ A} ≤ m →
    ∏ k, x k ≤ A ^ n ∧ (∏ k, x k = A ^ n → ∀ k, x k = A) := by
  intro m
  induction m with
  | zero =>
    intro x _ _ h
    have h1 : ∀ k, x k = A := by
      intro k
      by_contra hk
      have h2 : k ∈ ({k | x k ≠ A} : Finset (Fin n)) := by simpa using hk
      rw [card_eq_zero.1 (Nat.le_zero.1 h)] at h2
      exact notMem_empty _ h2
    exact ⟨by simp [h1], fun _ => h1⟩
  | succ m ih =>
    intro x hx hs h
    by_cases hall : ∀ k, x k = A
    · exact ⟨by simp [hall], fun _ => hall⟩
    have hz : ∑ k, (x k - A) = 0 := by
      rw [sum_sub_distrib, hs]; simp
    push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hex : (∃ i, x i < A) ∧ ∃ j, A < x j := by
      constructor
      · by_contra! hc
        have h1 := (sum_eq_zero_iff_of_nonneg
          fun k _ => sub_nonneg.2 (hc k)).1 hz k₀ (mem_univ _)
        exact hk₀ (sub_eq_zero.1 h1)
      · by_contra! hc
        have h1 := (sum_eq_zero_iff_of_nonpos
          fun k _ => sub_nonpos.2 (hc k)).1 hz k₀ (mem_univ _)
        exact hk₀ (sub_eq_zero.1 h1)
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hex
    have hij : i ≠ j := by rintro rfl; linarith
    obtain ⟨e1, e2, e3, e4, e5⟩ := smoothing_step hi hj
    set y := Function.update (Function.update x i A) j (x i + x j - A)
    have yi : y i = A := by simp [y, hij]
    have yj : y j = x i + x j - A := by simp [y]
    have hA : 0 < A := (hx i).trans_lt hi
    have hy : ∀ k, 0 ≤ y k := by
      intro k
      by_cases h1 : k = i
      · rw [h1, yi]; exact hA.le
      · by_cases h2 : k = j
        · rw [h2, yj]; linarith [hx i]
        · rw [e4 k h1 h2]; exact hx k
    obtain ⟨h1, -⟩ := ih y hy (e1.trans hs) (by lia)
    have hp : ∀ z : Fin n → ℝ, ∏ k, z k =
        z i * z j * ∏ k ∈ (univ.erase i).erase j, z k := fun z => by
      rw [mul_assoc, mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
        mul_prod_erase _ _ (mem_univ i)]
    have hP : ∏ k ∈ (univ.erase i).erase j, y k =
        ∏ k ∈ (univ.erase i).erase j, x k := prod_congr rfl fun k hk =>
      e4 k (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk)
    have hP0 : 0 ≤ ∏ k ∈ (univ.erase i).erase j, x k :=
      prod_nonneg fun k _ => hx k
    rw [hp y, hP] at h1
    have hlt : ∏ k, x k < A ^ n := by
      rw [hp x]
      rcases hP0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; positivity
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) h0) h1
    exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

open Finset in
/-- **The inequality of the means for `n` numbers**, proved by the smoothing
of the lesson: the product of `n` numbers that are not negative is at most the
`n`-th power of their arithmetic mean, with equality exactly when they are
all equal. -/
theorem means {x : Fin n → ℝ} (hn : 0 < n) (hx : ∀ k, 0 ≤ x k) :
    ∏ k, x k ≤ ((∑ k, x k) / n) ^ n ∧
    (∏ k, x k = ((∑ k, x k) / n) ^ n ↔ ∀ i j, x i = x j) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨h1, h2⟩ := smoothing (A := (∑ k, x k) / n) _ x hx
    (by field_simp) le_rfl
  refine ⟨h1, fun h i j => by rw [h2 h i, h2 h j], fun h => ?_⟩
  have h3 : ∀ k, x k = x ⟨0, hn⟩ := fun k => h _ _
  rw [prod_congr rfl fun k _ => h3 k, sum_congr rfl fun k _ => h3 k]
  simp [hn']

/-- The same with the root: geometric mean `≤` arithmetic mean. -/
theorem means_root {x : Fin n → ℝ} (hn : 0 < n) (hx : ∀ k, 0 ≤ x k) :
    (∏ k, x k) ^ (1 / (n : ℝ)) ≤ (∑ k, x k) / n ∧
    ((∏ k, x k) ^ (1 / (n : ℝ)) = (∑ k, x k) / n ↔ ∀ i j, x i = x j) := by
  have hP : 0 ≤ ∏ k, x k := Finset.prod_nonneg fun k _ => hx k
  have hA : 0 ≤ (∑ k, x k) / n :=
    div_nonneg (Finset.sum_nonneg fun k _ => hx k) n.cast_nonneg
  obtain ⟨h1, h2⟩ := means hn hx
  have h3 : (((∑ k, x k) / n) ^ n) ^ (1 / (n : ℝ)) = (∑ k, x k) / n := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hA hn.ne'
  constructor
  · calc (∏ k, x k) ^ (1 / (n : ℝ))
        ≤ (((∑ k, x k) / n) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hP h1 (by positivity)
      _ = _ := h3
  · rw [← h2]
    constructor
    · intro h
      rw [← h, one_div]
      exact (Real.rpow_inv_natCast_pow hP hn.ne').symm
    · intro h
      rw [h]; exact h3

/-- **The harmonic mean of `n` positive numbers** is at most the geometric
one: the inequality for the numbers `1/xₖ`. -/
theorem harmonic {x : Fin n → ℝ} (hn : 0 < n) (hx : ∀ k, 0 < x k) :
    n / ∑ k, 1 / x k ≤ (∏ k, x k) ^ (1 / (n : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hP : 0 < ∏ k, x k := Finset.prod_pos fun k _ => hx k
  have h1 := (means_root (x := fun k => 1 / x k) hn
    fun k => (one_div_pos.2 (hx k)).le).1
  have hS : 0 < ∑ k, 1 / x k :=
    Finset.sum_pos (fun k _ => one_div_pos.2 (hx k)) Finset.univ_nonempty
  have h2 : ∏ k, 1 / x k = (∏ k, x k)⁻¹ := by
    simp [Finset.prod_inv_distrib]
  rw [h2, Real.inv_rpow hP.le] at h1
  have hG : 0 < (∏ k, x k) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hP _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hS]
  rw [inv_le_comm₀ hG (by positivity), inv_div, div_le_iff₀ hS] at h1
  exact h1

/-- **Pólya's proof.** From `1 + t ≤ eᵗ` with `t = xₖ/A - 1`: the product of
the numbers `xₖ/A` is at most the exponential of the sum of the `t`, and this
sum is zero when `A` is the mean. -/
theorem polya {x : Fin n → ℝ} {A : ℝ} (hA : 0 < A) (hx : ∀ k, 0 ≤ x k)
    (hs : ∑ k, x k = n * A) : (∀ t : ℝ, 1 + t ≤ Real.exp t) ∧
    ∏ k, x k / A ≤ Real.exp (∑ k, (x k / A - 1)) ∧
    ∑ k, (x k / A - 1) = 0 := by
  have h0 : ∀ t : ℝ, 1 + t ≤ Real.exp t := fun t => by
    rw [add_comm]; exact Real.add_one_le_exp t
  refine ⟨h0, ?_, ?_⟩
  · rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ => div_nonneg (hx k) hA.le)
      fun k _ => ?_
    have := h0 (x k / A - 1)
    rwa [add_sub_cancel] at this
  · rw [Finset.sum_sub_distrib, ← Finset.sum_div, hs]
    simp [hA.ne']

end Means

/-! ### The number e -/

/-- **First use: `(1 + 1/n)ⁿ` increases.** The inequality of the means for
`n` numbers `1 + 1/n` and one number `1`. -/
theorem euler_increasing {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : (0 : ℝ) < 1 / n := by positivity
  set x : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => 1 + 1 / (n : ℝ) with hx
  have h0 : ∀ k, 0 ≤ x k := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [hx]
    · simp only [hx, Fin.cons_succ]; positivity
  obtain ⟨h1, h2⟩ := means n.succ_pos h0
  have hp : ∏ k, x k = (1 + 1 / (n : ℝ)) ^ n := by
    simp [hx, Fin.prod_univ_succ]
  have hs : (∑ k, x k) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n : ℝ) + 1) := by
    simp only [hx, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hp, hs] at h1 h2
  refine lt_of_le_of_ne h1 fun h => ?_
  have h3 := h2.1 h 0 (Fin.succ ⟨0, hn⟩)
  simp only [hx, Fin.cons_zero, Fin.cons_succ] at h3
  linarith

/-- **`(1 + 1/n)ⁿ⁺¹` decreases**: the inequality of the means for `n + 1`
numbers `n/(n+1)` and one number `1`. -/
theorem euler_decreasing {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2) < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x : Fin (n + 2) → ℝ := Fin.cons 1 fun _ => (n : ℝ) / (n + 1) with hx
  have h0 : ∀ k, 0 ≤ x k := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [hx]
    · simp only [hx, Fin.cons_succ]; positivity
  obtain ⟨h1, h2⟩ := means (n + 1).succ_pos h0
  have hp : ∏ k, x k = ((n : ℝ) / (n + 1)) ^ (n + 1) := by
    simp [hx, Fin.prod_univ_succ, div_pow]
  have hs : (∑ k, x k) / ((n + 1 + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) / (n + 2) := by
    simp only [hx, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h3 : ((n : ℝ) / (n + 1)) ^ (n + 1) <
      (((n : ℝ) + 1) / (n + 2)) ^ (n + 2) := by
    have h4 : (∑ k, x k) / (((n + 1).succ : ℕ) : ℝ) =
      ((n : ℝ) + 1) / (n + 2) := hs
    rw [hp, h4] at h1 h2
    refine lt_of_le_of_ne h1 fun h => ?_
    have h5 := h2.1 h 0 (Fin.succ 0)
    simp only [hx, Fin.cons_zero, Fin.cons_succ] at h5
    rw [eq_div_iff (by positivity)] at h5
    linarith
  have e1 : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2) =
      ((((n : ℝ) + 1) / (n + 2)) ^ (n + 2))⁻¹ := by
    rw [← inv_pow, inv_div]
    congr 1
    field_simp
    ring
  have e2 : (1 + 1 / (n : ℝ)) ^ (n + 1) =
      (((n : ℝ) / (n + 1)) ^ (n + 1))⁻¹ := by
    rw [← inv_pow, inv_div]
    congr 1
    field_simp
  rw [e1, e2]
  exact inv_strictAnti₀ (by positivity) h3

/-- **The number `e`** is the limit of `(1 + 1/n)ⁿ`; Mathlib's `Real.exp 1` is
the same number. -/
theorem euler_limit :
    Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) :=
  Real.tendsto_one_add_div_pow_exp 1

private lemma euler_chain {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    (1 + 1 / (n : ℝ)) ^ n ≤ (1 + 1 / (m : ℝ)) ^ m ∧
    (1 + 1 / (m : ℝ)) ^ (m + 1) ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ m hm ih =>
    have h1 := euler_increasing (hn.trans hm)
    have h2 := euler_decreasing (hn.trans hm)
    push_cast
    exact ⟨ih.1.trans h1.le, h2.le.trans ih.2⟩

/-- **The nested intervals of `e`.** For every `n ≥ 1` the number `e` lies
between `(1 + 1/n)ⁿ` and `(1 + 1/n)ⁿ⁺¹`, and the distance of the two is at
most `4/n`. -/
theorem euler_between {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < Real.exp 1 ∧
    Real.exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1) ∧
    (1 + 1 / (n : ℝ)) ^ (n + 1) - (1 + 1 / (n : ℝ)) ^ n ≤ 4 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : 1 ≤ n + 1 := by lia
  refine ⟨?_, ?_, ?_⟩
  · have h1 := euler_increasing hn
    refine h1.trans_le (ge_of_tendsto euler_limit
      (eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩))
    have h2 := (euler_chain hn1 hm).1
    push_cast at h2
    exact h2
  · have h1 := euler_decreasing hn
    have hlim : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ (m + 1)) atTop
        (𝓝 (Real.exp 1)) := by
      have h2 := euler_limit.mul
        (tendsto_const_nhds (x := (1 : ℝ)).add one_over_n.1)
      simpa [pow_succ] using h2
    refine lt_of_le_of_lt (le_of_tendsto hlim
      (eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩)) h1
    have h2 := (euler_chain hn1 hm).2
    push_cast at h2
    exact h2
  · have h2 := (euler_chain le_rfl hn).2
    have h3 : 0 < (1 + 1 / (n : ℝ)) ^ n := by positivity
    have h4 : 0 < 1 / (n : ℝ) := by positivity
    norm_num at h2
    rw [← one_div] at h2
    rw [pow_succ] at h2 ⊢
    rw [show (1 + 1 / (n : ℝ)) ^ n * (1 + 1 / n) - (1 + 1 / (n : ℝ)) ^ n =
      (1 + 1 / (n : ℝ)) ^ n * (1 / n) by ring, div_eq_mul_one_div (4 : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ h4.le
    nlinarith

private lemma pow_between {l x u l' u' : ℝ} (hl : 0 ≤ l) (h : l < x ∧ x < u)
    (h1 : l' ≤ l ^ 10) (h2 : u ^ 10 ≤ u') : l' < x ^ 10 ∧ x ^ 10 < u' :=
  ⟨h1.trans_lt (pow_lt_pow_left₀ h.1 hl (by simp)),
    (pow_lt_pow_left₀ h.2 (hl.trans h.1.le) (by simp)).trans_le h2⟩

private lemma euler_thousand : 2.716923 < (1 + 1 / 1000 : ℝ) ^ 1000 ∧
    (1 + 1 / 1000 : ℝ) ^ 1000 < 2.716924 := by
  have h1 : (1.0100451202 : ℝ) < (1 + 1 / 1000) ^ 10 ∧
      (1 + 1 / 1000 : ℝ) ^ 10 < 1.0100451203 := by norm_num
  have h2 := pow_between (l' := 1.10511569) (u' := 1.10511570)
    (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 := pow_between (l' := 2.716923) (u' := 2.716924)
    (by norm_num) h2 (by norm_num) (by norm_num)
  rw [← pow_mul, ← pow_mul, show 10 * (10 * 10) = 1000 by norm_num] at h3
  exact h3

/-- The values of the lesson, `n = 2, 10, 100, 1000`: `2.25`, `2.5937`,
`2.7048` and `2.71692`, to the digits shown. -/
theorem euler_values : (1 + 1 / 2 : ℝ) ^ 2 = 2.25 ∧
    |(1 + 1 / 10 : ℝ) ^ 10 - 2.5937| < 0.00005 ∧
    |(1 + 1 / 100 : ℝ) ^ 100 - 2.7048| < 0.00005 ∧
    |(1 + 1 / 1000 : ℝ) ^ 1000 - 2.71692| < 0.000005 := by
  have h1 : (1.104622 : ℝ) < (1 + 1 / 100) ^ 10 ∧
      (1 + 1 / 100 : ℝ) ^ 10 < 1.104623 := by norm_num
  have h2 := pow_between (l' := 2.70480) (u' := 2.70484)
    (by norm_num) h1 (by norm_num) (by norm_num)
  rw [← pow_mul, show 10 * 10 = 100 by norm_num] at h2
  refine ⟨by norm_num, by rw [abs_lt]; norm_num, ?_, ?_⟩
  · generalize (1 + 1 / 100 : ℝ) ^ 100 = y at h2 ⊢
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2]
  · have h3 := euler_thousand
    generalize (1 + 1 / 1000 : ℝ) ^ 1000 = y at h3 ⊢
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2]

/-- The interval of `n = 1000`: `2.71692 < e < 2.71965`, from the powers
alone. -/
theorem euler_enclosure : 2.71692 < (1 + 1 / 1000 : ℝ) ^ 1000 ∧
    (1 + 1 / 1000 : ℝ) ^ 1001 < 2.71965 ∧
    2.71692 < Real.exp 1 ∧ Real.exp 1 < 2.71965 := by
  have h1 := euler_thousand
  have h2 : ∀ x : ℝ, x ^ 1001 = x ^ 1000 * x := fun x => pow_succ x 1000
  obtain ⟨h3, h4, -⟩ := euler_between (n := 1000) (by norm_num)
  rw [Nat.cast_ofNat] at h3 h4
  rw [h2] at h4 ⊢
  generalize (1 + 1 / 1000 : ℝ) ^ 1000 = y at h1 h3 h4 ⊢
  exact ⟨by linarith [h1.1], by linarith [h1.2], by linarith [h1.1],
    by linarith [h1.2]⟩

/-! ### Heron's iteration -/

/-- Heron's step for the square root of `c`: the arithmetic mean of `x` and
`c/x`, whose geometric mean is `√c`. -/
noncomputable def heron (c x : ℝ) : ℝ := (x + c / x) / 2

/-- **Second use: Heron's step stays above the root.** For `x > 0` the
product of `x` and `c/x` is `c`, so their arithmetic mean is at least `√c`,
with equality only for `x = √c`. -/
theorem heron_above {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    x * (c / x) = c ∧ √c ≤ heron c x ∧ (heron c x = √c ↔ x = √c) := by
  have h1 : x * (c / x) = c := by field_simp
  have h2 := means_two hx.le (div_nonneg hc hx.le)
  have h3 := means_two_equality hx.le (div_nonneg hc hx.le)
  rw [h1] at h2 h3
  refine ⟨h1, h2, ?_⟩
  rw [heron, eq_comm, h3, eq_div_iff hx.ne', eq_comm (b := √c),
    Real.sqrt_eq_iff_mul_self_eq hc hx.le]
  exact eq_comm

/-- **The error of Heron's step** is the square of the old error divided by
`2x`. -/
theorem heron_error {c x : ℝ} (hc : 0 ≤ c) (hx : x ≠ 0) :
    heron c x - √c = (x - √c) ^ 2 / (2 * x) := by
  have h := Real.sq_sqrt hc
  rw [heron]
  field_simp
  nlinarith

/-- **The nested intervals of Heron.** For `x ≥ √c` the root lies between
`c/x` and `x`; the next interval lies inside this one and is at most half as
long. -/
theorem heron_nested {c x : ℝ} (hc : 0 < c) (hx : √c ≤ x) :
    c / x ≤ √c ∧ c / x ≤ c / heron c x ∧ c / heron c x ≤ √c ∧
    √c ≤ heron c x ∧ heron c x ≤ x ∧
    heron c x - c / heron c x ≤ (x - c / x) / 2 := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have key : ∀ y, √c ≤ y → c / y ≤ √c := fun y hy => by
    rw [div_le_iff₀ (hs.trans_le hy)]
    nlinarith [Real.sq_sqrt hc.le]
  have hx0 : 0 < x := hs.trans_le hx
  have h1 := key x hx
  have h2 := (heron_above hc.le hx0).2.1
  have h3 : heron c x ≤ x := by rw [heron]; linarith
  have h4 : c / x ≤ c / heron c x :=
    div_le_div_of_nonneg_left hc.le (hs.trans_le h2) h3
  refine ⟨h1, h4, key _ h2, h2, h3, ?_⟩
  have h5 : heron c x - c / x = (x - c / x) / 2 := by rw [heron]; ring
  linarith

/-- **Heron's iteration converges** to `√c` from every start `x > 0`: after
the first step the error is at least halved each time. -/
theorem heron_limit {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (∀ n : ℕ, 0 ≤ (heron c)^[n + 1] x - √c ∧
      (heron c)^[n + 1] x - √c ≤ (heron c x - √c) / 2 ^ n) ∧
    Tendsto (fun n => (heron c)^[n] x) atTop (𝓝 (√c)) := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have h1 : ∀ n : ℕ, 0 ≤ (heron c)^[n + 1] x - √c ∧
      (heron c)^[n + 1] x - √c ≤ (heron c x - √c) / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using (heron_above hc.le hx).2.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set y := (heron c)^[n + 1] x
      have hy : √c ≤ y := by linarith [ih.1]
      have hy0 : 0 < y := hs.trans_le hy
      refine ⟨by linarith [(heron_above hc.le hy0).2.1], ?_⟩
      have h2 : heron c y - √c ≤ (y - √c) / 2 := by
        rw [heron_error hc.le hy0.ne', div_le_div_iff₀ (by positivity)
          two_pos]
        nlinarith
      calc heron c y - √c ≤ (y - √c) / 2 := h2
        _ ≤ (heron c x - √c) / 2 ^ n / 2 := by linarith [ih.2]
        _ = (heron c x - √c) / 2 ^ (n + 1) := by rw [pow_succ, div_div]
  refine ⟨h1, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have h2 : Tendsto (fun n : ℕ => (heron c x - √c) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h3 := squeeze (N := 0) tendsto_const_nhds h2 fun n _ => h1 n
  simpa using h3.add_const (√c)

/-- The steps for `√2` from `x = 1`: `3/2`, `17/12`, `577/408`,
`665857/470832`. -/
theorem heron_steps : heron 2 1 = 3 / 2 ∧ heron 2 (3 / 2) = 17 / 12 ∧
    heron 2 (17 / 12) = 577 / 408 ∧
    heron 2 (577 / 408) = 665857 / 470832 := by
  norm_num [heron]

/-- Their errors: `17/12 - √2 = 0.00245…`, `577/408 - √2 = 2.12… · 10⁻⁶`,
`665857/470832 - √2 = 1.59… · 10⁻¹²`. The number of correct digits
doubles. -/
theorem heron_errors :
    (0.00245 < 17 / 12 - √2 ∧ 17 / 12 - √2 < 0.00246) ∧
    (2.12e-6 < 577 / 408 - √2 ∧ 577 / 408 - √2 < 2.13e-6) ∧
    (1.59e-12 < 665857 / 470832 - √2 ∧
      665857 / 470832 - √2 < 1.6e-12) := by
  have h1 : (1.4142135623730 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 1.4142135623731 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : (1.4142135623730950 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h4 : √2 < 1.4142135623730951 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-! ## Limits of functions and continuity -/

section Functions

variable {D : Set ℝ} {f g : ℝ → ℝ} {a L M : ℝ}

/-- **The limit of a function on `D` at the point `a`**, with `ε` and `δ`. In
Mathlib `𝓝[D \ {a}] a` are the points of `D` near `a`, without `a`. -/
theorem function_limit_definition :
    Tendsto f (𝓝[D \ {a}] a) (𝓝 L) ↔ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D,
      0 < |x - a| → |x - a| < δ → |f x - L| < ε := by
  simp only [Metric.tendsto_nhdsWithin_nhds, Real.dist_eq]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h1⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx h2 h3 =>
      h1 ⟨hx, sub_ne_zero.1 (abs_pos.1 h2)⟩ h3⟩
  · intro h ε hε
    obtain ⟨δ, hδ, h1⟩ := h ε hε
    exact ⟨δ, hδ, fun {x} hx h2 =>
      h1 x hx.1 (abs_pos.2 (sub_ne_zero.2 hx.2)) h2⟩

/-- **The same by sequences**: `f(xₙ) → L` for every sequence in `D` that
tends to `a` and avoids `a`. -/
theorem function_limit_sequences : Tendsto f (𝓝[D \ {a}] a) (𝓝 L) ↔
    ∀ x : ℕ → ℝ, (∀ n, x n ∈ D ∧ x n ≠ a) → Tendsto x atTop (𝓝 a) →
      Tendsto (fun n => f (x n)) atTop (𝓝 L) := by
  rw [tendsto_iff_seq_tendsto]
  constructor
  · intro h x hx hxa
    exact h x (tendsto_nhdsWithin_iff.2
      ⟨hxa, Eventually.of_forall fun n => hx n⟩)
  · intro h x hx
    obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    refine (tendsto_add_atTop_iff_nat N).1 (h (fun n => x (n + N))
      (fun n => hN _ (Nat.le_add_left _ _))
      ((tendsto_add_atTop_iff_nat N).2 h1))

/-- If some sequence in `D` tends to `a` and avoids `a`, there is at most one
limit. -/
theorem function_limit_unique
    (ha : ∃ x : ℕ → ℝ, (∀ n, x n ∈ D ∧ x n ≠ a) ∧ Tendsto x atTop (𝓝 a))
    (h1 : Tendsto f (𝓝[D \ {a}] a) (𝓝 L))
    (h2 : Tendsto f (𝓝[D \ {a}] a) (𝓝 M)) : L = M := by
  obtain ⟨x, hx, hxa⟩ := ha
  exact tendsto_nhds_unique (function_limit_sequences.1 h1 x hx hxa)
    (function_limit_sequences.1 h2 x hx hxa)

/-- **The rules for limits of functions**: sums, products, quotients, and the
squeeze. -/
theorem function_limit_rules (hf : Tendsto f (𝓝[D \ {a}] a) (𝓝 L))
    (hg : Tendsto g (𝓝[D \ {a}] a) (𝓝 M)) :
    Tendsto (fun x => f x + g x) (𝓝[D \ {a}] a) (𝓝 (L + M)) ∧
    Tendsto (fun x => f x * g x) (𝓝[D \ {a}] a) (𝓝 (L * M)) ∧
    (M ≠ 0 → Tendsto (fun x => f x / g x) (𝓝[D \ {a}] a) (𝓝 (L / M))) ∧
    (L = M → ∀ k : ℝ → ℝ, (∀ x ∈ D, x ≠ a → f x ≤ k x ∧ k x ≤ g x) →
      Tendsto k (𝓝[D \ {a}] a) (𝓝 L)) := by
  refine ⟨hf.add hg, hf.mul hg, fun h => hf.div hg h, fun h k hk => ?_⟩
  have h1 : ∀ᶠ x in 𝓝[D \ {a}] a, f x ≤ k x ∧ k x ≤ g x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hk x hx.1 hx.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf (h ▸ hg)
    (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2)

/-- **Continuity on `D` at the point `a`**: the limit exists and is the value
`f(a)`; the same with `ε` and `δ`; the same by sequences. Continuity on `D`
is continuity at every point of `D`. -/
theorem continuous_definition :
    (ContinuousWithinAt f D a ↔ Tendsto f (𝓝[D \ {a}] a) (𝓝 (f a))) ∧
    (ContinuousWithinAt f D a ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, |x - a| < δ → |f x - f a| < ε) ∧
    (ContinuousWithinAt f D a ↔ ∀ x : ℕ → ℝ, (∀ n, x n ∈ D) →
      Tendsto x atTop (𝓝 a) → Tendsto (fun n => f (x n)) atTop
        (𝓝 (f a))) ∧
    (ContinuousOn f D ↔ ∀ b ∈ D, ContinuousWithinAt f D b) := by
  refine ⟨continuousWithinAt_sdiff_self.symm, ?_, ?_, Iff.rfl⟩
  · rw [Metric.continuousWithinAt_iff]
    simp only [Real.dist_eq]
  · constructor
    · intro h x hx hxa
      exact h.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxa, Eventually.of_forall hx⟩)
    · intro h
      refine tendsto_iff_seq_tendsto.2 fun x hx => ?_
      obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 hx
      obtain ⟨N, hN⟩ := eventually_atTop.1 h2
      exact (tendsto_add_atTop_iff_nat N).1 (h (fun n => x (n + N))
        (fun n => hN _ (Nat.le_add_left _ _))
        ((tendsto_add_atTop_iff_nat N).2 h1))

/-- **The rules.** Sums, products, quotients with a denominator other than
zero, and compositions of continuous functions are continuous. -/
theorem continuous_rules (hf : ContinuousWithinAt f D a)
    (hg : ContinuousWithinAt g D a) :
    ContinuousWithinAt (fun x => f x + g x) D a ∧
    ContinuousWithinAt (fun x => f x * g x) D a ∧
    (g a ≠ 0 → ContinuousWithinAt (fun x => f x / g x) D a) ∧
    ∀ (E : Set ℝ) (k : ℝ → ℝ), MapsTo f D E →
      ContinuousWithinAt k E (f a) →
      ContinuousWithinAt (fun x => k (f x)) D a :=
  ⟨hf.add hg, hf.mul hg, fun h => hf.div hg h,
    fun _ _ hE hk => hk.comp hf hE⟩

end Functions

/-- Polynomials, `|x|`, `√x`, `sin`, `cos` and the exponential function are
continuous everywhere where they are defined. -/
theorem continuous_examples : (∀ p : Polynomial ℝ,
      Continuous fun x => p.eval x) ∧ Continuous (fun x : ℝ => |x|) ∧
    Continuous Real.sqrt ∧ Continuous Real.sin ∧ Continuous Real.cos ∧
    Continuous Real.exp :=
  ⟨fun p => p.continuous, continuous_abs, Real.continuous_sqrt,
    Real.continuous_sin, Real.continuous_cos, Real.continuous_exp⟩

/-- **The square of side 3.** If `|x - 3| < δ` with `δ = min(1, ε/7)`, then
`|x² - 9| < ε`. For `ε = 0.01` this `δ` is `1/700`, and the side `3.0014`
gives the area `9.0084…`. -/
theorem square_tolerance {x ε : ℝ} (hε : 0 < ε)
    (h : |x - 3| < min 1 (ε / 7)) : 0 < min 1 (ε / 7) ∧ |x ^ 2 - 9| < ε ∧
    min 1 ((0.01 : ℝ) / 7) = 1 / 700 ∧
    (9.0084 < (3.0014 : ℝ) ^ 2 ∧ (3.0014 : ℝ) ^ 2 < 9.0085) := by
  refine ⟨lt_min one_pos (by positivity), ?_, ?_, by norm_num⟩
  · have h1 := abs_lt.1 (h.trans_le (min_le_left _ _))
    have h2 := h.trans_le (min_le_right _ _)
    rw [show x ^ 2 - 9 = (x + 3) * (x - 3) by ring, abs_mul]
    have h3 : |x + 3| < 7 := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
    have h4 := abs_nonneg (x - 3)
    nlinarith [abs_nonneg (x + 3)]
  · rw [min_eq_right (by norm_num)]; norm_num

/-- **`sin(1/x)` has no limit at `0`**: along `1/(2πn)` its values are `0`,
along `1/(2πn + π/2)` they are `1`. -/
theorem sin_inverse_no_limit :
    (∀ n : ℕ, Real.sin (1 / (1 / (2 * Real.pi * n))) = 0 ∧
      Real.sin (1 / (1 / (2 * Real.pi * n + Real.pi / 2))) = 1) ∧
    ¬ ∃ L, Tendsto (fun x => Real.sin (1 / x)) (𝓝[Ioc 0 1 \ {0}] 0)
      (𝓝 L) := by
  have hpi := Real.pi_gt_three
  have h1 : ∀ n : ℕ, Real.sin (1 / (1 / (2 * Real.pi * n))) = 0 := fun n => by
    rw [one_div_one_div, show 2 * Real.pi * n = ((2 * n : ℕ) : ℝ) * Real.pi by
      push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have h2 : ∀ n : ℕ,
      Real.sin (1 / (1 / (2 * Real.pi * n + Real.pi / 2))) = 1 := fun n => by
    rw [one_div_one_div, show 2 * Real.pi * n + Real.pi / 2 =
      Real.pi / 2 + n * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_div_two]
  refine ⟨fun n => ⟨h1 n, h2 n⟩, ?_⟩
  rintro ⟨L, hL⟩
  have t0 : Tendsto (fun n : ℕ => 2 * Real.pi * ((n + 1 : ℕ) : ℝ)) atTop
      atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop (by positivity)
  have hx := function_limit_sequences.1 hL
    (fun n => 1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))) (fun n => by
      have h3 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ n.zero_le
      have h4 : 1 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by nlinarith
      exact ⟨⟨by positivity, by rw [div_le_one (by linarith)]; exact h4⟩,
        by positivity⟩) (tendsto_const_nhds.div_atTop t0)
  have hy := function_limit_sequences.1 hL
    (fun n => 1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ) + Real.pi / 2))
    (fun n => by
      have h3 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ n.zero_le
      have h4 : 1 ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) + Real.pi / 2 := by
        nlinarith
      exact ⟨⟨by positivity, by rw [div_le_one (by linarith)]; exact h4⟩,
        by positivity⟩)
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ t0))
  simp only [h1] at hx
  simp only [h2] at hy
  have e1 := tendsto_nhds_unique hx tendsto_const_nhds
  have e2 := tendsto_nhds_unique hy tendsto_const_nhds
  norm_num [e1] at e2

/-! ### The limit of `sin x / x` -/

section Areas

open MeasureTheory

/-- The triangle with the vertices `0`, `P` and `Q`. -/
def triangle (P Q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ p = u • P + v • Q}

/-- The sector of the unit disc between the angles `0` and `x`. -/
def sector (x : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r t : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ t ∧ t ≤ x ∧
    p = (r * Real.cos t, r * Real.sin t)}

/-- The half of the unit square has the area `1/2`. -/
private lemma half_square :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      ENNReal.ofReal (1 / 2) := by
  have hm : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm.measurableSet]
  have h : ∀ u : ℝ, volume (Prod.mk u ⁻¹'
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) =
      (Icc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (1 - u)) u := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hu, ← sub_zero (1 - u), ← Real.volume_Icc]
      congr 1
      ext v
      constructor
      · rintro ⟨-, h2, h3⟩
        exact ⟨h2, by simp only at h3; linarith⟩
      · rintro ⟨h2, h3⟩
        exact ⟨hu.1, h2, by simp only; linarith⟩
    · rw [indicator_of_notMem hu]
      convert measure_empty (μ := volume)
      ext v
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      exact hu ⟨h1, by linarith⟩
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun u : ℝ => 1 - u).integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc
        fun u hu => sub_nonneg.2 hu.2)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y) 1, integral_id]
  norm_num

/-- The area of a triangle is half the determinant of two of its sides. -/
private lemma triangle_area (P Q : ℝ × ℝ) : volume (triangle P Q) =
    ENNReal.ofReal (|P.1 * Q.2 - Q.1 * P.2| / 2) := by
  have h : triangle P Q =
      Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![P.1, Q.1; P.2, Q.2] ''
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    ext p
    constructor
    · rintro ⟨u, v, hu, hv, h, rfl⟩
      refine ⟨(u, v), ⟨hu, hv, h⟩, ?_⟩
      rw [Matrix.toLin_finTwoProd_apply]
      ext <;> simp <;> ring
    · rintro ⟨⟨u, v⟩, ⟨hu, hv, h⟩, rfl⟩
      refine ⟨u, v, hu, hv, h, ?_⟩
      rw [Matrix.toLin_finTwoProd_apply]
      ext <;> simp <;> ring
  rw [h, Measure.addHaar_image_linearMap, half_square, LinearMap.det_toLin,
    Matrix.det_fin_two_of, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- The area of the sector is half its angle, computed in polar
coordinates. -/
private lemma sector_area {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi) :
    volume (sector x) = ENNReal.ofReal (x / 2) := by
  have hm : MeasurableSet (sector x) := by
    have h : sector x =
        (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) ''
          (Icc 0 1 ×ˢ Icc 0 x) := by
      ext p
      constructor
      · rintro ⟨r, t, hr, hr1, ht, htx, rfl⟩
        exact ⟨(r, t), ⟨⟨hr, hr1⟩, ⟨ht, htx⟩⟩, rfl⟩
      · rintro ⟨⟨r, t⟩, ⟨⟨hr, hr1⟩, ⟨ht, htx⟩⟩, rfl⟩
        exact ⟨r, t, hr, hr1, ht, htx, rfl⟩
    rw [h]
    exact ((isCompact_Icc.prod isCompact_Icc).image
      (by fun_prop)).measurableSet
  have hsub : Ioc (0 : ℝ) 1 ×ˢ Icc 0 x ⊆ polarCoord.target := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    exact ⟨hr.1, by linarith [ht.1], by linarith [ht.2]⟩
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (sector x).indicator 1 (polarCoord.symm p) =
        (Ioc (0 : ℝ) 1 ×ˢ Icc 0 x).indicator
          (fun p => ENNReal.ofReal p.1) p := by
    rintro ⟨r, t⟩ hp
    have h2 : polarCoord.symm (r, t) ∈ sector x ↔
        (r, t) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc 0 x := by
      constructor
      · rintro ⟨s, u, hs, hs1, hu, hux, h⟩
        have hr : 0 < r := hp.1
        have h3 : r ^ 2 = s ^ 2 := by
          have e1 : r * Real.cos t = s * Real.cos u := congrArg Prod.fst h
          have e2 : r * Real.sin t = s * Real.sin u := congrArg Prod.snd h
          have e3 := Real.sin_sq_add_cos_sq t
          have e4 := Real.sin_sq_add_cos_sq u
          calc r ^ 2 = (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := by
                linear_combination -r ^ 2 * e3
            _ = s ^ 2 := by rw [e1, e2]; linear_combination s ^ 2 * e4
        have h4 : r = s := (pow_left_inj₀ hr.le hs two_ne_zero).1 h3
        have h5 : (s, u) ∈ polarCoord.target :=
          ⟨h4 ▸ hr, by linarith, by linarith⟩
        have h6 : (r, t) = (s, u) := polarCoord.symm.injOn hp h5 h
        rw [h6]
        exact ⟨⟨h4 ▸ hr, hs1⟩, hu, hux⟩
      · rintro ⟨hr, ht⟩
        exact ⟨r, t, hr.1.le, hr.2, ht.1, ht.2, rfl⟩
    by_cases h3 : (r, t) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc 0 x
    · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3)]
      simp
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h => h3 (h2.1 h)]
      simp
  rw [← lintegral_indicator_one hm, ← lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun polarCoord.open_target.measurableSet key,
    setLIntegral_indicator (measurableSet_Ioc.prod measurableSet_Icc),
    inter_eq_left.2 hsub, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h2 := lintegral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (ν := volume.restrict (Icc (0 : ℝ) x)) (f := fun r => ENNReal.ofReal r)
    (g := fun _ => 1) (by fun_prop) (by fun_prop)
  simp only [mul_one] at h2
  have h3 : IntegrableOn (fun r : ℝ => r) (Ioc 0 1) volume :=
    continuous_id.integrableOn_Ioc
  rw [h2, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ← ofReal_integral_eq_lintegral_ofReal h3
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hr.1.le),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← ENNReal.ofReal_mul (by simp)]
  congr 1
  simp
  ring

/-- **The three areas.** Let `0 < x < π/2`. The triangle with the vertices
`0`, `(1, 0)`, `(cos x, sin x)` lies in the sector, the sector lies in the
right triangle with the vertices `0`, `(1, 0)`, `(1, tan x)`, and the areas
are `½ sin x`, `½ x`, `½ tan x`. -/
theorem sector_between {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi / 2) :
    triangle (1, 0) (Real.cos x, Real.sin x) ⊆ sector x ∧
    sector x ⊆ triangle (1, 0) (1, Real.tan x) ∧
    volume (triangle (1, 0) (Real.cos x, Real.sin x)) =
      ENNReal.ofReal (Real.sin x / 2) ∧
    volume (sector x) = ENNReal.ofReal (x / 2) ∧
    volume (triangle (1, 0) (1, Real.tan x)) =
      ENNReal.ofReal (Real.tan x / 2) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  refine ⟨?_, ?_, ?_, sector_area h0 (by linarith), ?_⟩
  · rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    have e1 := Real.sin_sq_add_cos_sq x
    have e2 := Real.cos_le_one x
    set p := u + v * Real.cos x with hp
    set q := v * Real.sin x with hq
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by positivity
    have h2 : p ^ 2 + q ^ 2 ≤ (u + v) ^ 2 := by
      have : p ^ 2 + q ^ 2 = u ^ 2 + 2 * (u * v) * Real.cos x + v ^ 2 := by
        rw [hp, hq]; linear_combination v ^ 2 * e1
      rw [this]
      nlinarith [mul_nonneg hu hv]
    have h3 : √(p ^ 2 + q ^ 2) ≤ u + v :=
      (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
    have hsum : (u • ((1 : ℝ), (0 : ℝ)) + v • (Real.cos x, Real.sin x)) =
        (p, q) := by ext <;> simp [hp, hq]
    rw [hsum]
    rcases (Real.sqrt_nonneg (p ^ 2 + q ^ 2)).eq_or_lt with hr | hr
    · have h4 : p ^ 2 + q ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).1 hr.symm
      have h5 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have h6 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, h0.le, by simp [h5, h6]⟩
    · set r := √(p ^ 2 + q ^ 2) with hrdef
      have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
      have h5 : p / r ≤ 1 := by
        rw [div_le_one hr]
        nlinarith [sq_nonneg q]
      have h6 : -1 ≤ p / r := by
        have : 0 ≤ p / r := by positivity
        linarith
      have h7 : Real.cos (Real.arccos (p / r)) = p / r :=
        Real.cos_arccos h6 h5
      have h8 : Real.sin (Real.arccos (p / r)) = q / r := by
        rw [Real.sin_arccos, show 1 - (p / r) ^ 2 = (q / r) ^ 2 by
          field_simp; linarith, Real.sqrt_sq (by positivity)]
      refine ⟨r, Real.arccos (p / r), hr.le, h3.trans huv,
        Real.arccos_nonneg _, ?_, ?_⟩
      · rw [← Real.arccos_cos h0.le (by linarith)]
        refine Real.arccos_le_arccos ?_
        rw [le_div_iff₀ hr]
        nlinarith [mul_nonneg hu (sub_nonneg.2 e2)]
      · rw [h7, h8, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
  · rintro _ ⟨r, t, hr, hr1, ht0, htx, rfl⟩
    have h2 : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
    have h3 : 0 ≤ Real.sin (x - t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at h3
    refine ⟨r * Real.cos t - r * Real.sin t / Real.tan x,
      r * Real.sin t / Real.tan x, ?_, by positivity, ?_, ?_⟩
    · rw [Real.tan_eq_sin_div_cos, sub_nonneg, div_div_eq_mul_div,
        div_le_iff₀ hs]
      nlinarith
    · rw [sub_add_cancel]
      nlinarith [Real.cos_le_one t]
    · ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
          zero_add]
        field_simp
  · rw [triangle_area]
    congr 1
    simp [abs_of_pos hs]
  · rw [triangle_area]
    congr 1
    simp [abs_of_pos ht]

/-- **The comparison of the areas.** For `0 < x < π/2` it gives
`½ sin x < ½ x < ½ tan x`, hence `cos x < sin x / x < 1`. (From the areas
come the inequalities `≤`, for the angle `x/2` too; the double angle makes
them strict.) -/
theorem sine_between {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi / 2) :
    (Real.sin x / 2 < x / 2 ∧ x / 2 < Real.tan x / 2) ∧
    Real.cos x < Real.sin x / x ∧ Real.sin x / x < 1 := by
  have key : Real.sin (x / 2) ≤ x / 2 ∧ x / 2 ≤ Real.tan (x / 2) := by
    obtain ⟨i1, i2, a1, a2, a3⟩ :=
      sector_between (half_pos h0) (by linarith : x / 2 < Real.pi / 2)
    have j1 := measure_mono (μ := volume) i1
    have j2 := measure_mono (μ := volume) i2
    rw [a1, a2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at j1
    rw [a2, a3, ENNReal.ofReal_le_ofReal_iff (div_nonneg
      (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos h0)
        (by linarith)).le two_pos.le)] at j2
    constructor <;> linarith
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos h0) (by linarith)
  have hc : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hC : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have e1 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have e3 := Real.sin_sq_add_cos_sq (x / 2)
  have h2 : Real.sin x < x := by
    have h : Real.cos (x / 2) < 1 := by nlinarith
    nlinarith
  have h3 : x < Real.tan x := by
    have h := key.2
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at h
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hC]
    refine lt_of_mul_lt_mul_right (a := Real.cos (x / 2)) ?_ hc.le
    nlinarith [mul_pos hs hc]
  refine ⟨⟨by linarith, by linarith⟩, ?_, by rwa [div_lt_one h0]⟩
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hC] at h3
  rw [lt_div_iff₀ h0]
  linarith

end Areas

/-- The same for all `x ≠ 0` between `-π/2` and `π/2`, since `cos x` and
`sin x / x` keep their values under the mirror `x ↦ -x`. -/
theorem sine_between_abs {x : ℝ} (h0 : x ≠ 0) (h1 : |x| < Real.pi / 2) :
    Real.cos x < Real.sin x / x ∧ Real.sin x / x < 1 := by
  have h2 := (sine_between (abs_pos.2 h0) h1).2
  rcases abs_choice x with h | h
  · rwa [h] at h2
  · rwa [h, Real.cos_neg, Real.sin_neg, neg_div_neg_eq] at h2

/-- **`sin x / x → 1` as `x → 0`**, by the squeeze between `cos x` and `1`. -/
theorem sine_limit :
    Tendsto (fun x => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) := by
    have h := Real.continuous_cos.tendsto 0
    rw [Real.cos_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ x : ℝ in 𝓝[≠] 0,
      Real.cos x < Real.sin x / x ∧ Real.sin x / x < 1 := by
    have h3 : ∀ᶠ x : ℝ in 𝓝 0, |x| < Real.pi / 2 :=
      (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
        (by rw [abs_zero]; positivity)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x hx h0
    exact sine_between_abs h0 hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (h2.mono fun _ h => h.1.le) (h2.mono fun _ h => h.2.le)

/-- With `x = 0.1`: `cos 0.1 = 0.99500…` and `sin 0.1 / 0.1 = 0.99833…`. -/
theorem sine_tenth : (0.995 < Real.cos 0.1 ∧ Real.cos 0.1 < 0.99501) ∧
    0.998334 < Real.sin 0.1 / 0.1 ∧ Real.sin 0.1 / 0.1 < 0.998335 := by
  have h1 := Real.sum_lt_cos (x := 0.1) (by norm_num) (n := 4)
    (by decide) (by decide)
  have h2 := Real.cos_lt_sum (x := 0.1) (by norm_num) (n := 3)
    (by decide) (by decide)
  have h3 := Real.sum_lt_sin_of_pos (x := 0.1) (by norm_num) (n := 4)
    (by decide) (by decide)
  have h4 := Real.sin_lt_sum_of_pos (x := 0.1) (by norm_num) (n := 3)
    (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3 h4
  refine ⟨⟨by norm_num; linarith, by norm_num; linarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-- **In degrees** the same limit is `π/180 = 0.0174532…`: this is why the
angle is measured by the arc. -/
theorem sine_degrees :
    Tendsto (fun x => Real.sin (Real.pi * x / 180) / x) (𝓝[≠] 0)
      (𝓝 (Real.pi / 180)) ∧
    0.0174532 < Real.pi / 180 ∧ Real.pi / 180 < 0.0174533 := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun x : ℝ => Real.pi / 180 * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_const_mul (Real.pi / 180)).tendsto (0 : ℝ)
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero (by positivity) hx
  have h2 := (sine_limit.comp h1).const_mul (Real.pi / 180)
  rw [mul_one] at h2
  refine ⟨h2.congr' ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp only [Function.comp_apply]
    rw [show Real.pi * x / 180 = Real.pi / 180 * x by ring]
    field_simp
  · linarith [Real.pi_gt_d6]
  · linarith [Real.pi_lt_d6]

/-- **`(1 - cos x)/x² → 1/2` as `x → 0`**, from `1 - cos x = 2 sin²(x/2)`. -/
theorem cosine_limit :
    (∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2) ∧
    Tendsto (fun x => (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h0 : ∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have h : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  refine ⟨h0, ?_⟩
  have h1 : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)
      simp only [id, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_ne_zero hx two_ne_zero
  have h2 := ((sine_limit.comp h1).pow 2).const_mul (1 / 2)
  rw [one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  rw [h0]
  simp only [Function.comp_apply]
  field_simp

/-! ### The symbols `o`, `O` and `∼` -/

section Symbols

open Asymptotics

/-- **The three symbols.** Let `g(x) ≠ 0` for all `x` near `a` (near `a` or
near infinity: `l` is any filter). `f = o(g)` means `f/g → 0`; `f = O(g)`
means `|f| ≤ C |g|` near `a` for some `C`; `f ∼ g` means `f/g → 1`, and this
is the same as `f - g = o(g)`. -/
theorem symbols {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : ∀ᶠ x in l, g x ≠ 0) :
    (f =o[l] g ↔ Tendsto (fun x => f x / g x) l (𝓝 0)) ∧
    (f =O[l] g ↔ ∃ C, ∀ᶠ x in l, |f x| ≤ C * |g x|) ∧
    (f ~[l] g ↔ Tendsto (fun x => f x / g x) l (𝓝 1)) ∧
    (f ~[l] g ↔ (fun x => f x - g x) =o[l] g) := by
  refine ⟨isLittleO_iff_tendsto' (hg.mono fun x h1 h2 => absurd h2 h1), ?_,
    isEquivalent_iff_tendsto_one hg, Iff.rfl⟩
  simp only [isBigO_iff, Real.norm_eq_abs]

/-- **One example for each symbol**, as `x → 0`: `1 - cos x = o(x)`,
`1 - cos x = O(x²)` with the constant `1/2`, `1 - cos x ∼ x²/2`,
`sin x ∼ x`. -/
theorem symbols_cosine :
    (fun x => 1 - Real.cos x) =o[𝓝[≠] 0] (fun x : ℝ => x) ∧
    (∀ x : ℝ, |1 - Real.cos x| ≤ 1 / 2 * |x ^ 2|) ∧
    (fun x => 1 - Real.cos x) =O[𝓝[≠] 0] (fun x : ℝ => x ^ 2) ∧
    (fun x => 1 - Real.cos x) ~[𝓝[≠] 0] (fun x : ℝ => x ^ 2 / 2) ∧
    Real.sin ~[𝓝[≠] 0] (fun x : ℝ => x) := by
  have h0 : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ^ 2 ≠ 0 :=
    h0.mono fun x h => pow_ne_zero 2 h
  have hb : ∀ x : ℝ, |1 - Real.cos x| ≤ 1 / 2 * |x ^ 2| := fun x => by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one x]), abs_of_nonneg
      (sq_nonneg x)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hO : (fun x => 1 - Real.cos x) =O[𝓝[≠] 0] (fun x : ℝ => x ^ 2) :=
    (symbols h2).2.1.2 ⟨1 / 2, Eventually.of_forall hb⟩
  refine ⟨?_, hb, hO, ?_, ((symbols h0).2.2.1).2 sine_limit⟩
  · refine hO.trans_isLittleO ?_
    rw [(symbols h0).1]
    have h3 : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine h3.congr' (h0.mono fun x hx => ?_)
    field_simp
  · rw [(symbols (h2.mono fun x h => div_ne_zero h two_ne_zero)).2.2.1]
    have h3 := cosine_limit.2.const_mul 2
    norm_num at h3
    refine h3.congr' (h0.mono fun x hx => ?_)
    field_simp

/-- `n² + n ∼ n²` as `n → ∞`, although the difference `n` grows beyond every
bound: `∼` compares the quotient. -/
theorem symbols_square :
    (fun n : ℕ => (n : ℝ) ^ 2 + n) ~[atTop] (fun n : ℕ => (n : ℝ) ^ 2) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 + n) - (n : ℝ) ^ 2) atTop atTop := by
  have h0 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn =>
      Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hn)
  constructor
  · rw [(symbols (h0.mono fun n h => pow_ne_zero 2 h)).2.2.1]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add one_over_n.1
    rw [add_zero] at h1
    refine h1.congr' (h0.mono fun n hn => ?_)
    field_simp
  · simpa using tendsto_natCast_atTop_atTop

end Symbols

/-! ## Three theorems on a closed interval -/

/-- One step of the bisection for a function `f` with `f ≤ 0` at the left end
and `f ≥ 0` at the right end of the interval `I = (left, right)`: the middle
replaces the end at which `f` has the same sign. -/
noncomputable def halve (f : ℝ → ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  if f ((I.1 + I.2) / 2) ≤ 0 then ((I.1 + I.2) / 2, I.2)
  else (I.1, (I.1 + I.2) / 2)

/-- **The intermediate value theorem, proved by bisection.** Let `f` be
continuous on `[a, b]` and `f(a) ≤ 0 ≤ f(b)`. After `n` steps the interval has
the length `(b - a)/2ⁿ` and `f` still has the two signs at its ends; the
intervals are nested; their common point `c` is a zero of `f`; and the middle
of the `n`-th interval is at most `(b - a)/2ⁿ⁺¹` away from `c`. -/
theorem bisection {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    (∀ n, f ((halve f)^[n] (a, b)).1 ≤ 0 ∧ 0 ≤ f ((halve f)^[n] (a, b)).2 ∧
      ((halve f)^[n] (a, b)).2 - ((halve f)^[n] (a, b)).1 =
        (b - a) / 2 ^ n) ∧
    ∃ c ∈ Icc a b, f c = 0 ∧ ∀ n,
      c ∈ Icc ((halve f)^[n] (a, b)).1 ((halve f)^[n] (a, b)).2 ∧
      |(((halve f)^[n] (a, b)).1 + ((halve f)^[n] (a, b)).2) / 2 - c| ≤
        (b - a) / 2 ^ (n + 1) := by
  set p : ℕ → ℝ × ℝ := fun n => (halve f)^[n] (a, b) with hp
  have hs : ∀ n, p (n + 1) = halve f (p n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, f (p n).1 ≤ 0 ∧ 0 ≤ f (p n).2 ∧
      (p n).2 - (p n).1 = (b - a) / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨ha, hb, by simp [hp]⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [hs, halve]
      split_ifs with hm
      · refine ⟨hm, h2, ?_⟩
        simp only; rw [pow_succ, ← div_div, ← h3]; ring
      · refine ⟨h1, (not_le.1 hm).le, ?_⟩
        simp only; rw [pow_succ, ← div_div, ← h3]; ring
  have hle : ∀ n, (p n).1 ≤ (p n).2 := fun n => by
    have h1 := (inv n).2.2
    have h2 : 0 ≤ (b - a) / 2 ^ n :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have step : ∀ n, (p n).1 ≤ (p (n + 1)).1 ∧ (p (n + 1)).2 ≤ (p n).2 := by
    intro n
    have h1 := hle n
    rw [hs, halve]
    split_ifs
    · exact ⟨by simp only; linarith, le_rfl⟩
    · exact ⟨le_rfl, by simp only; linarith⟩
  have hmono : Monotone fun n => (p n).1 :=
    monotone_nat_of_le_succ fun n => (step n).1
  have hanti : Antitone fun n => (p n).2 :=
    antitone_nat_of_succ_le fun n => (step n).2
  have hlen : Tendsto (fun n => (p n).2 - (p n).1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (b - a) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact h1.congr fun n => (inv n).2.2.symm
  obtain ⟨c, ⟨hc, h1, h2⟩, -⟩ :=
    (nested_intervals hmono hanti hle).2 hlen
  have hin : ∀ n, (p n).1 ∈ Icc a b ∧ (p n).2 ∈ Icc a b := fun n =>
    ⟨⟨hmono n.zero_le, (hle n).trans (hanti n.zero_le)⟩,
      ⟨(hmono n.zero_le).trans (hle n), hanti n.zero_le⟩⟩
  have hcab : c ∈ Icc a b := hc 0
  have h3 := (continuous_definition.2.2.1.1 (hf c hcab)) _
    (fun n => (hin n).1) h1
  have h4 := (continuous_definition.2.2.1.1 (hf c hcab)) _
    (fun n => (hin n).2) h2
  refine ⟨inv, c, hcab, le_antisymm ?_ ?_, fun n => ⟨hc n, ?_⟩⟩
  · exact le_of_tendsto' h3 fun n => (inv n).1
  · exact ge_of_tendsto' h4 fun n => (inv n).2.1
  · have h5 := hc n
    have h6 := (inv n).2.2
    rw [pow_succ, ← div_div, ← h6, abs_le]
    constructor <;> linarith [h5.1, h5.2]

/-- **The intermediate value theorem.** A continuous function on `[a, b]`
takes every value between `f(a)` and `f(b)`. -/
theorem intermediate_values {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : f a ≤ d ∧ d ≤ f b ∨ f b ≤ d ∧ d ≤ f a) :
    ∃ c ∈ Icc a b, f c = d := by
  rcases hd with h | h
  · obtain ⟨c, hc, h1, -⟩ := (bisection hab (hf.sub continuousOn_const)
      (sub_nonpos.2 h.1) (sub_nonneg.2 h.2)).2
    exact ⟨c, hc, sub_eq_zero.1 h1⟩
  · obtain ⟨c, hc, h1, -⟩ := (bisection (f := fun x => d - f x) hab
      (continuousOn_const.sub hf) (sub_nonpos.2 h.2) (sub_nonneg.2 h.1)).2
    exact ⟨c, hc, (sub_eq_zero.1 h1).symm⟩

/-- **`cos x = x` has exactly one solution**, between `0.7390851` and
`0.7390852`; and `cos 0.739085` is `0.739085` to six decimals. -/
theorem cos_fixed : (∃! x : ℝ, Real.cos x = x) ∧
    (∀ x : ℝ, Real.cos x = x → 0.7390851 < x ∧ x < 0.7390852) ∧
    |Real.cos 0.739085 - 0.739085| < 0.0000005 := by
  have hpi := Real.pi_gt_three
  have c1 : (0.7390851 : ℝ) < Real.cos 0.7390851 := by
    have h := Real.sum_lt_cos (x := 0.7390851) (by norm_num) (n := 6)
      (by decide) (by decide)
    refine lt_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have c2 : Real.cos 0.7390852 < 0.7390852 := by
    have h := Real.cos_lt_sum (x := 0.7390852) (by norm_num) (n := 7)
      (by decide) (by decide)
    refine lt_trans h ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have key : ∀ x y : ℝ, Real.cos x = x → 0 ≤ y → y ≤ 1 →
      (y < Real.cos y → y < x) ∧ (Real.cos y < y → x < y) := by
    intro x y hx h0 h1
    have hx1 : x ≤ 1 := hx ▸ Real.cos_le_one x
    have hx2 : -1 ≤ x := hx ▸ Real.neg_one_le_cos x
    have hx0 : 0 < x := by
      rw [← hx]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    constructor
    · intro h
      by_contra hc
      rw [not_lt] at hc
      have := Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hc
      linarith
    · intro h
      by_contra hc
      rw [not_lt] at hc
      have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hc
      linarith
  have hb : ∀ x : ℝ, Real.cos x = x → 0.7390851 < x ∧ x < 0.7390852 :=
    fun x hx => ⟨(key x _ hx (by norm_num) (by norm_num)).1 c1,
      (key x _ hx (by norm_num) (by norm_num)).2 c2⟩
  have hd : |Real.cos 0.739085 - 0.739085| < 0.0000005 := by
    have h1 := Real.sum_lt_cos (x := 0.739085) (by norm_num) (n := 6)
      (by decide) (by decide)
    have h2 := Real.cos_lt_sum (x := 0.739085) (by norm_num) (n := 7)
      (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 ⊢
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨?_, hb, hd⟩
  obtain ⟨c, -, hc⟩ := intermediate_values (f := fun x => x - Real.cos x)
    (d := 0) (a := 0) (b := 1) zero_le_one
    (continuous_id.sub Real.continuous_cos).continuousOn
    (Or.inl ⟨by simp, by simpa using Real.cos_le_one 1⟩)
  have hc' : Real.cos c = c := (sub_eq_zero.1 hc).symm
  refine ⟨c, hc', fun y hy => ?_⟩
  have hy1 := hb y hy
  have hc1 := hb c hc'
  rcases lt_trichotomy y c with h | h | h
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hy1.1])
      (by linarith [hc1.2]) h
    simp only at hy
    linarith
  · exact h
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hc1.1])
      (by linarith [hy1.2]) h
    simp only at hy
    linarith

/-- On `[0, 1]` the sign of `y - cos y` tells on which side of the solution
`y` lies. -/
private lemma cos_sign {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (y ≤ 0.7390851 → y - Real.cos y ≤ 0) ∧
    (0.7390852 ≤ y → ¬ y - Real.cos y ≤ 0) := by
  have hpi := Real.pi_gt_three
  obtain ⟨⟨c, hc, -⟩, hb, -⟩ := cos_fixed
  have h2 := hb c hc
  constructor
  · intro h
    have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [h2.2])
      (by linarith [h2.1] : y ≤ c)
    linarith
  · intro h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h2.1])
      (by linarith) (by linarith [h2.2] : c ≤ y)
    rw [not_le]
    linarith [h2.2]

/-- **The first seven steps for `x - cos x` on `[0, 1]`**: the middles `1/2`,
`3/4`, `5/8`, `11/16`, `23/32`, `47/64`, `95/128` replace the left, right,
left, left, left, left, right end. -/
theorem cos_bisection : let f : ℝ → ℝ := fun x => x - Real.cos x
    halve f (0, 1) = (1 / 2, 1) ∧
    halve f (1 / 2, 1) = (1 / 2, 3 / 4) ∧
    halve f (1 / 2, 3 / 4) = (5 / 8, 3 / 4) ∧
    halve f (5 / 8, 3 / 4) = (11 / 16, 3 / 4) ∧
    halve f (11 / 16, 3 / 4) = (23 / 32, 3 / 4) ∧
    halve f (23 / 32, 3 / 4) = (47 / 64, 3 / 4) ∧
    halve f (47 / 64, 3 / 4) = (47 / 64, 95 / 128) ∧
    (halve f)^[7] (0, 1) = (47 / 64, 95 / 128) := by
  intro f
  have L : ∀ l r m : ℝ, (l + r) / 2 = m → 0 ≤ m → m ≤ 0.7390851 →
      halve f (l, r) = (m, r) := by
    intro l r m h h0 h1
    simp only [halve, h]
    rw [ite_eq_left ((cos_sign h0 (by linarith)).1 h1)]
  have R : ∀ l r m : ℝ, (l + r) / 2 = m → 0.7390852 ≤ m → m ≤ 1 →
      halve f (l, r) = (l, m) := by
    intro l r m h h0 h1
    simp only [halve, h]
    rw [ite_eq_right ((cos_sign (by linarith) h1).2 h0)]
  have e1 : halve f (0, 1) = (1 / 2, 1) :=
    L _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e2 : halve f (1 / 2, 1) = (1 / 2, 3 / 4) :=
    R _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e3 : halve f (1 / 2, 3 / 4) = (5 / 8, 3 / 4) :=
    L _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e4 : halve f (5 / 8, 3 / 4) = (11 / 16, 3 / 4) :=
    L _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e5 : halve f (11 / 16, 3 / 4) = (23 / 32, 3 / 4) :=
    L _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e6 : halve f (23 / 32, 3 / 4) = (47 / 64, 3 / 4) :=
    L _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e7 : halve f (47 / 64, 3 / 4) = (47 / 64, 95 / 128) :=
    R _ _ _ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨e1, e2, e3, e4, e5, e6, e7, ?_⟩
  rw [Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2,
    Function.iterate_succ_apply, e3, Function.iterate_succ_apply, e4,
    Function.iterate_succ_apply, e5, Function.iterate_succ_apply, e6,
    Function.iterate_succ_apply, e7, Function.iterate_zero_apply]

/-- **Twenty steps for six decimals.** From an interval of length `1` the
middle after `n` steps is at most `1/2ⁿ⁺¹` away from the zero, and this is at
most half a unit of the sixth decimal exactly for `n ≥ 20`. -/
theorem twenty_steps (n : ℕ) :
    1 / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 * (1 / 10 ^ 6) ↔ 20 ≤ n := by
  rw [show (1 : ℝ) / 2 * (1 / 10 ^ 6) = 1 / (2 * 10 ^ 6) by norm_num,
    one_div_le_one_div (by positivity) (by positivity), pow_succ (2 : ℝ) n]
  constructor
  · intro h
    by_contra hn
    have h1 : (2 : ℝ) ^ n ≤ 2 ^ 19 :=
      pow_le_pow_right₀ one_le_two (by lia)
    norm_num at h h1
    linarith
  · intro hn
    have h1 : (2 : ℝ) ^ 20 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    norm_num at h1 ⊢
    linarith

/-- **Roots exist.** For `n ≥ 1` and `y ≥ 0` exactly one `x ≥ 0` has
`xⁿ = y`. -/
theorem roots_exist {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, 0 ≤ x ∧ x ^ n = y := by
  have hn0 : n ≠ 0 := by lia
  have h1 : y ≤ (1 + y) ^ n := by
    calc y ≤ (1 + y) ^ 1 := by linarith [pow_one (1 + y)]
      _ ≤ (1 + y) ^ n := pow_le_pow_right₀ (by linarith) hn
  obtain ⟨c, hc, h2⟩ := intermediate_values (f := fun x => x ^ n) (d := y)
    (a := 0) (b := 1 + y) (by linarith) (continuous_pow n).continuousOn
    (Or.inl ⟨by simpa [hn0] using hy, h1⟩)
  exact ⟨c, ⟨hc.1, h2⟩, fun x hx =>
    (pow_left_inj₀ hx.1 hc.1 hn0).1 (hx.2.trans h2.symm)⟩

/-- **A continuous function with integer values on an interval is
constant.** -/
theorem integer_valued {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hz : ∀ x ∈ Icc a b, ∃ k : ℤ, f x = k) : ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  obtain ⟨k, hk⟩ := hz x hx
  obtain ⟨m, hm⟩ := hz a ⟨le_rfl, hab⟩
  by_contra hne
  have hkm : k ≠ m := fun h => hne (by rw [hk, hm, h])
  obtain ⟨c, hc, h1⟩ := intermediate_values
    (d := ((min k m : ℤ) : ℝ) + 1 / 2) hx.1 (hf.mono hsub) (by
      rw [hk, hm]
      rcases lt_or_gt_of_ne hkm with h | h
      · right
        rw [min_eq_left h.le]
        have : ((k : ℝ)) + 1 ≤ m := by exact_mod_cast h
        constructor <;> linarith
      · left
        rw [min_eq_right h.le]
        have : ((m : ℝ)) + 1 ≤ k := by exact_mod_cast h
        constructor <;> linarith)
  obtain ⟨j, hj⟩ := hz c (hsub hc)
  rw [hj] at h1
  have h2 : (2 * j : ℤ) = 2 * min k m + 1 := by
    have : (2 * j : ℝ) = 2 * ((min k m : ℤ) : ℝ) + 1 := by linarith
    exact_mod_cast this
  lia

/-- **Two failures of the intermediate value theorem.** A function with a
jump: `-1` for `x < 1/2` and `1` from there on, changes its sign on `[0, 1]`
without a zero. On the fractions the continuous function `x² - 2` changes its
sign between `1` and `2` without a zero. -/
theorem intermediate_values_fail :
    (let s : ℝ → ℝ := fun x => if x < 1 / 2 then -1 else 1;
      s 0 < 0 ∧ 0 < s 1 ∧ ∀ x, s x ≠ 0) ∧
    (let f : ℚ → ℚ := fun x => x ^ 2 - 2;
      Continuous f ∧ f 1 < 0 ∧ 0 < f 2 ∧ ∀ x, f x ≠ 0) := by
  refine ⟨⟨by norm_num, by norm_num, fun x => ?_⟩, by fun_prop, by norm_num,
    by norm_num, fun x hx => no_fraction x (sub_eq_zero.1 hx)⟩
  dsimp only
  split_ifs <;> norm_num

/-- **On a closed bounded interval no sequence can escape**: some subsequence
has its limit in the interval. -/
theorem no_escape {a b : ℝ} {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc a b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ c ∈ Icc a b, Tendsto (fun k => x (φ k)) atTop (𝓝 c) := by
  obtain ⟨φ, hφ, c, hc⟩ := bolzano_weierstrass (x := x)
    ⟨max |a| |b|, fun n => abs_le_max_abs_abs (hx n).1 (hx n).2⟩
  exact ⟨φ, hφ, c, ⟨limit_keeps_le tendsto_const_nhds hc (N := 0)
    fun k _ => (hx (φ k)).1, limit_keeps_le hc tendsto_const_nhds (N := 0)
    fun k _ => (hx (φ k)).2⟩, hc⟩

/-- The largest value, by the proof of the lesson: the values have a supremum
`M`, points with `f(xₙ) → M` have a subsequence with a limit `d` in `[a, b]`,
and `f(d) = M`. -/
private lemma largest_value {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ d ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f d := by
  have hb : ∃ M, ∀ y ∈ f '' Icc a b, y ≤ M := by
    by_contra! h
    choose y hy hny using fun n : ℕ => h n
    choose x hx hxy using hy
    obtain ⟨φ, hφ, c, hc, hxc⟩ := no_escape hx
    have h1 := continuous_definition.2.2.1.1 (hf c hc) (fun k => x (φ k))
      (fun k => hx _) hxc
    have h2 : Tendsto (fun k => f (x (φ k))) atTop atTop :=
      tendsto_atTop_mono (fun k => by
        rw [hxy]
        exact (Nat.cast_le.2 (hφ.id_le k)).trans (hny _).le)
        tendsto_natCast_atTop_atTop
    exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1
  obtain ⟨M, hM, -⟩ := sup_axiom (S := f '' Icc a b)
    ⟨f a, a, ⟨le_rfl, hab⟩, rfl⟩ hb
  have h3 : ∀ n : ℕ, ∃ x ∈ Icc a b, M - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    obtain ⟨y, ⟨x, hx, rfl⟩, h⟩ := (sup_definition.1 hM).2
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, h⟩
  choose x hx hxM using h3
  obtain ⟨φ, hφ, d, hd, hxd⟩ := no_escape hx
  have h4 := continuous_definition.2.2.1.1 (hf d hd) (fun k => x (φ k))
    (fun k => hx _) hxd
  have h5 : Tendsto (fun k => f (x (φ k))) atTop (𝓝 M) := by
    refine squeeze (x := fun k => M - 1 / ((φ k : ℝ) + 1))
      (z := fun _ => M) ?_ tendsto_const_nhds (N := 0)
      fun k _ => ⟨(hxM _).le, hM.1 ⟨_, hx _, rfl⟩⟩
    have h6 := (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa [Function.comp_def] using h6.const_sub M
  have h6 : f d = M := limit_unique h4 h5
  exact ⟨d, hd, fun y hy => h6 ▸ hM.1 ⟨y, hy, rfl⟩⟩

/-- **Weierstrass.** A continuous function on `[a, b]` has a smallest and a
largest value, and takes exactly the values between them. -/
theorem extreme_values {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc a b,
      (∀ x ∈ Icc a b, f c ≤ f x ∧ f x ≤ f d) ∧
      f '' Icc a b = Icc (f c) (f d) := by
  obtain ⟨d, hd, h2⟩ := largest_value hab hf
  obtain ⟨c, hc, h1⟩ := largest_value hab hf.neg
  have h3 : ∀ x ∈ Icc a b, f c ≤ f x ∧ f x ≤ f d := fun x hx =>
    ⟨neg_le_neg_iff.1 (h1 x hx), h2 x hx⟩
  refine ⟨c, hc, d, hd, h3, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h3 x hx
  · rcases le_total c d with h | h
    · obtain ⟨e, he, h4⟩ := intermediate_values h
        (hf.mono (Icc_subset_Icc hc.1 hd.2)) (Or.inl hy)
      exact ⟨e, ⟨hc.1.trans he.1, he.2.trans hd.2⟩, h4⟩
    · obtain ⟨e, he, h4⟩ := intermediate_values h
        (hf.mono (Icc_subset_Icc hd.1 hc.2)) (Or.inr hy)
      exact ⟨e, ⟨hd.1.trans he.1, he.2.trans hc.2⟩, h4⟩

/-- **Three failures of Weierstrass's theorem.** `1/x` is continuous on
`(0, 1]` and has no upper bound; `x` on `[0, 1)` stays below `1` and has no
largest value; on the closed interval `[0, 1]` the function that is `x` for
`x < 1` and `0` at `1` has a jump and no largest value. -/
theorem extreme_values_fail :
    (ContinuousOn (fun x : ℝ => 1 / x) (Ioc 0 1) ∧
      ¬ ∃ M, ∀ x ∈ Ioc (0 : ℝ) 1, 1 / x ≤ M) ∧
    (IsLUB (Ico (0 : ℝ) 1) 1 ∧
      ¬ ∃ d ∈ Ico (0 : ℝ) 1, ∀ x ∈ Ico (0 : ℝ) 1, x ≤ d) ∧
    (let g : ℝ → ℝ := fun x => if x < 1 then x else 0;
      ¬ ∃ d ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ g d) := by
  have key : ¬ ∃ d ∈ Ico (0 : ℝ) 1, ∀ x ∈ Ico (0 : ℝ) 1, x ≤ d := by
    rintro ⟨d, hd, h⟩
    have := h ((d + 1) / 2) ⟨by linarith [hd.1], by linarith [hd.2]⟩
    linarith [hd.2]
  refine ⟨⟨continuousOn_const.div continuousOn_id fun x hx => hx.1.ne', ?_⟩,
    ⟨isLUB_Ico one_pos, key⟩, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
    have h1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have h2 := hM (1 / n) ⟨by positivity,
      by rw [div_le_one (by linarith)]; exact h1.le⟩
    rw [one_div_one_div] at h2
    linarith [(le_max_left M 1).trans_lt hn]
  · rintro g ⟨d, hd, h⟩
    by_cases h1 : d < 1
    · refine key ⟨d, ⟨hd.1, h1⟩, fun x hx => ?_⟩
      have h3 := h x ⟨hx.1, hx.2.le⟩
      simpa [g, h1, hx.2] using h3
    · have h2 := h (1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num [g, h1] at h2

/-- **The definition of uniform continuity**: one `δ` for all points. -/
theorem uniform_definition {f : ℝ → ℝ} {D : Set ℝ} :
    UniformContinuousOn f D ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ D, ∀ y ∈ D, |x - y| < δ → |f x - f y| < ε := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [Real.dist_eq]

/-- **Heine and Cantor.** Every continuous function on `[a, b]` is uniformly
continuous: for `ε > 0` one `δ` serves for all points. The proof is that of
the lesson, by contradiction. -/
theorem uniform_on_closed {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ → |f x - f y| < ε := by
  by_contra! h
  obtain ⟨ε, hε, h⟩ := h
  have h' : ∀ n : ℕ, ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      |x - y| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |f x - f y| :=
    fun n => h _ (by positivity)
  choose x hx y hy hxy hfe using h'
  obtain ⟨φ, hφ, c, hc, hxc⟩ := no_escape hx
  have h1 : Tendsto (fun k => y (φ k)) atTop (𝓝 c) := by
    have h2 : Tendsto (fun k => x (φ k) - y (φ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hxy (φ k)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hφ.tendsto_atTop)
    simpa using hxc.sub h2
  have h3 := continuous_definition.2.2.1.1 (hf c hc) _
    (fun k => hx (φ k)) hxc
  have h4 := continuous_definition.2.2.1.1 (hf c hc) _
    (fun k => hy (φ k)) h1
  have h5 := (h3.sub h4).abs
  rw [sub_self, abs_zero] at h5
  have h6 := limit_keeps_le (tendsto_const_nhds (x := ε)) h5 (N := 0)
    fun k _ => hfe (φ k)
  linarith

/-- **Three failures of uniform continuity.** (1) `1/x` on `(0, 1]`: the
points `1/n` and `1/(n+1)` come together, the values stay `1` apart.
(2) `sin(1/x)` on `(0, 1]` is bounded and still fails. (3) `x²` on the whole
line: the points `n` and `n + 1/n` have values more than `2` apart. -/
theorem uniform_fails :
    (¬ ∃ δ > 0, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1,
      |x - y| < δ → |1 / x - 1 / y| < 1) ∧
    (ContinuousOn (fun x => Real.sin (1 / x)) (Ioc 0 1) ∧
      (∀ x, |Real.sin (1 / x)| ≤ 1) ∧
      ¬ ∃ δ > 0, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1,
        |x - y| < δ → |Real.sin (1 / x) - Real.sin (1 / y)| < 1) ∧
    ¬ ∃ δ > 0, ∀ x y : ℝ, |x - y| < δ → |x ^ 2 - y ^ 2| < 2 := by
  have hpi := Real.pi_gt_three
  refine ⟨?_, ⟨?_, fun x => Real.abs_sin_le_one _, ?_⟩, ?_⟩
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 1)
    have h1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have h2 : 1 / δ < n := (le_max_left _ _).trans_lt hn
    have h3 : (0 : ℝ) < n := by linarith
    have h4 := h (1 / n) ⟨by positivity, by
      rw [div_le_one h3]; linarith⟩ (1 / (n + 1)) ⟨by positivity, by
      rw [div_le_one (by linarith)]; linarith⟩ (by
        have h5 : (1 : ℝ) / n - 1 / (n + 1) = 1 / (n * (n + 1)) := by
          field_simp
          ring
        rw [h5, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ] at h2
        nlinarith)
    rw [one_div_one_div, one_div_one_div] at h4
    norm_num at h4
  · exact Real.continuous_sin.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne')
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 1)
    have h1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have h2 : 1 / δ < n := (le_max_left _ _).trans_lt hn
    have h3 : (0 : ℝ) < n := by linarith
    have h6 : (n : ℝ) < 2 * Real.pi * n := by nlinarith
    have h7 : 2 * Real.pi * n < 2 * Real.pi * n + Real.pi / 2 := by linarith
    have h4 := h (1 / (2 * Real.pi * n)) ⟨by positivity, by
      rw [div_le_one (by linarith)]; linarith⟩
      (1 / (2 * Real.pi * n + Real.pi / 2)) ⟨by positivity, by
      rw [div_le_one (by linarith)]; linarith⟩ (by
        have h8 : 1 / (2 * Real.pi * n + Real.pi / 2) <
            1 / (2 * Real.pi * n) :=
          one_div_lt_one_div_of_lt (by linarith) h7
        have h9 : 0 < 1 / (2 * Real.pi * n + Real.pi / 2) := by positivity
        have h10 : 1 / (2 * Real.pi * n) < 1 / n :=
          one_div_lt_one_div_of_lt h3 h6
        have h11 : 1 / (n : ℝ) < δ := by
          rw [div_lt_iff₀ h3]
          rw [div_lt_iff₀ hδ] at h2
          linarith
        rw [abs_of_pos (by linarith)]
        linarith)
    rw [(sin_inverse_no_limit.1 n).1, (sin_inverse_no_limit.1 n).2] at h4
    norm_num at h4
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have h3 : (0 : ℝ) < n := lt_trans (by positivity) hn
    have h4 := h (n + 1 / n) n (by
      rw [add_sub_cancel_left, abs_of_pos (by positivity), div_lt_iff₀ h3]
      rw [div_lt_iff₀ hδ] at hn
      linarith)
    have h5 : ((n : ℝ) + 1 / n) ^ 2 - (n : ℝ) ^ 2 = 2 + 1 / (n : ℝ) ^ 2 := by
      field_simp
      ring
    rw [h5, abs_of_pos (by positivity)] at h4
    have h6 : 0 < 1 / (n : ℝ) ^ 2 := by positivity
    linarith

/-! ## The exercises -/

/-- **Exercise 1.** The set of the numbers `n/(n+1)`, `n = 1, 2, …`, has the
least upper bound `1`, which does not belong to it, and the smallest element
`1/2`. -/
theorem ex_bounds : let S : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = n / (n + 1)};
    IsLUB S 1 ∧ (1 : ℝ) ∉ S ∧ IsLeast S (1 / 2) := by
  intro S
  refine ⟨sup_definition.2 ⟨?_, fun ε hε => ?_⟩, ?_, ⟨1, le_rfl, ?_⟩, ?_⟩
  · rintro _ ⟨n, -, rfl⟩
    rw [div_le_one (by positivity)]
    linarith
  · obtain ⟨n, hn, h⟩ := archimedes.2 ε hε
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨n / (n + 1), ⟨n, hn, rfl⟩, ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) < 1 / n :=
      one_div_lt_one_div_of_lt hn' (by linarith)
    have h2 : (n : ℝ) / (n + 1) = 1 - 1 / (n + 1) := by
      field_simp
      ring
    linarith
  · rintro ⟨n, -, h⟩
    rw [eq_div_iff (by positivity)] at h
    linarith
  · norm_num
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith

/-- **Exercise 2.** `√(n² + n) - n = 1/(√(1 + 1/n) + 1) → 1/2`; for `n = 100`
the value is `0.4988`, to the digits shown. -/
theorem ex_conjugate :
    (∀ n : ℕ, 1 ≤ n → √((n : ℝ) ^ 2 + n) - n = 1 / (√(1 + 1 / n) + 1)) ∧
    Tendsto (fun n : ℕ => √((n : ℝ) ^ 2 + n) - n) atTop (𝓝 (1 / 2)) ∧
    |√((100 : ℝ) ^ 2 + 100) - 100 - 0.4988| < 0.00005 := by
  have h : ∀ n : ℕ, 1 ≤ n →
      √((n : ℝ) ^ 2 + n) - n = 1 / (√(1 + 1 / n) + 1) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : √((n : ℝ) ^ 2 + n) = n * √(1 + 1 / n) := by
      rw [show (n : ℝ) ^ 2 + n = n ^ 2 * (1 + 1 / n) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
    have h2 := Real.sq_sqrt (show 0 ≤ 1 + 1 / (n : ℝ) by positivity)
    have h3 := Real.sqrt_nonneg (1 + 1 / (n : ℝ))
    rw [h1, eq_div_iff (by positivity)]
    have h4 : (n : ℝ) * (1 / n) = 1 := by field_simp
    nlinarith
  have h5 : (100.49875 : ℝ) < √((100 : ℝ) ^ 2 + 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6 : √((100 : ℝ) ^ 2 + 100) < 100.49876 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨h, ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have h1 := (one_over_n.1.const_add 1).sqrt.add_const 1
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div h1 (by norm_num)
  norm_num at h2
  refine Tendsto.congr' ?_ (by simpa using h2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [h n hn]
  simp

/-- **Exercise 3, Heron's own example.** A triangle with the sides `7`, `8`,
`9` has the area `√720`: Mathlib has his formula. From `27` one step gives
`26 5/6`, whose square is `720 1/36`; the error is `0.00051…`. -/
theorem ex_heron : (∀ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      dist (t.points 0) (t.points 1) = 7 →
      dist (t.points 0) (t.points 2) = 8 →
      dist (t.points 1) (t.points 2) = 9 → t.volume = √720) ∧
    heron 720 27 = 26 + 5 / 6 ∧ ((26 : ℝ) + 5 / 6) ^ 2 = 720 + 1 / 36 ∧
    0.00051 < heron 720 27 - √720 ∧ heron 720 27 - √720 < 0.00052 := by
  have h1 : (26.832815 : ℝ) < √720 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √720 < 26.832816 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : heron 720 27 = 26 + 5 / 6 := by norm_num [heron]
  refine ⟨fun t h7 h8 h9 => ?_, h3, by norm_num, ?_, ?_⟩
  · rw [t.volume_eq_sqrt_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1)
      (i₃ := 2) (by decide) (by decide) (by decide), h7, h8, h9]
    norm_num
  all_goals rw [h3]; norm_num at h1 h2 ⊢; linarith

/-- Heron's expression for the perimeter `12`. -/
private lemma twelve {a b c : ℝ} (hs : a + b + c = 12) (ha : a ≤ 6)
    (hb : b ≤ 6) (hc : c ≤ 6) :
    6 * (6 - a) * (6 - b) * (6 - c) ≤ 48 ∧
    (6 * (6 - a) * (6 - b) * (6 - c) = 48 ↔ a = 4 ∧ b = 4 ∧ c = 4) := by
  have h := means (n := 3) (x := ![6 - a, 6 - b, 6 - c]) (by norm_num)
    (by intro k; fin_cases k <;> simp <;> linarith)
  simp only [Fin.prod_univ_three, Fin.sum_univ_three] at h
  have hsum : (6 - a + (6 - b) + (6 - c)) / 3 = 2 := by linarith
  simp only [Matrix.cons_val, Nat.cast_ofNat, hsum] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by nlinarith, ⟨fun h3 => ?_, ?_⟩⟩
  · have h4 := h2.1 (by nlinarith)
    have h5 := h4 0 1
    have h6 := h4 1 2
    simp only [Matrix.cons_val] at h5 h6
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **Exercise 4.** Let a triangle have the sides `a`, `b`, `c` and the
perimeter `12`. The square of its area is `6(6 - a)(6 - b)(6 - c)`, the area
is at most `√48 = 4√3`, and it is `√48` only for `a = b = c = 4`. -/
theorem ex_triangle (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b c : ℝ} (ha : dist (t.points 0) (t.points 1) = a)
    (hb : dist (t.points 0) (t.points 2) = b)
    (hc : dist (t.points 1) (t.points 2) = c) (hs : a + b + c = 12) :
    t.volume ^ 2 = 6 * (6 - a) * (6 - b) * (6 - c) ∧ t.volume ≤ √48 ∧
    (t.volume = √48 ↔ a = 4 ∧ b = 4 ∧ c = 4) ∧ √48 = 4 * √3 := by
  have h1 := t.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1)
    (i₃ := 2) (by decide) (by decide) (by decide)
  simp only [ha, hb, hc, hs] at h1
  norm_num at h1
  have t1 := dist_triangle (t.points 0) (t.points 1) (t.points 2)
  have t2 := dist_triangle (t.points 0) (t.points 2) (t.points 1)
  have t3 := dist_triangle (t.points 1) (t.points 0) (t.points 2)
  rw [dist_comm (t.points 2) (t.points 1)] at t2
  rw [dist_comm (t.points 1) (t.points 0)] at t3
  rw [ha, hb, hc] at t1 t2 t3
  obtain ⟨h2, h3⟩ := twelve hs (by linarith) (by linarith) (by linarith)
  have h4 : 0 ≤ t.volume := t.volume_pos.le
  refine ⟨h1, ?_, ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (h1.trans_le h2)
  · rw [← h3, ← h1]
    constructor
    · intro h; rw [h, Real.sq_sqrt (by norm_num)]
    · intro h; rw [← h, Real.sqrt_sq h4]
  · rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **Exercise 5.** If `T` is continuous and has the period `2π` (the
temperature along the equator), then two opposite points have the same
temperature. -/
theorem ex_equator {T : ℝ → ℝ} (hT : Continuous T)
    (hp : ∀ φ, T (φ + 2 * Real.pi) = T φ) :
    ∃ φ ∈ Icc 0 Real.pi, T φ = T (φ + Real.pi) := by
  have hc : Continuous fun φ => T φ - T (φ + Real.pi) :=
    hT.sub (hT.comp (continuous_add_const Real.pi))
  have h1 : T Real.pi - T (Real.pi + Real.pi) =
      -(T 0 - T (0 + Real.pi)) := by
    have h2 := hp 0
    rw [zero_add] at h2 ⊢
    rw [← two_mul, h2]
    ring
  obtain ⟨φ, h2, h3⟩ := intermediate_values (d := 0) Real.pi_pos.le
    hc.continuousOn (by
      rw [h1]
      rcases le_total (T 0 - T (0 + Real.pi)) 0 with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨by linarith, h⟩)
  exact ⟨φ, h2, sub_eq_zero.1 h3⟩

/-- **Exercise 6.** `|√x - √y| ≤ √|x - y|`, so `√x` is uniformly continuous on
`[0, ∞)` with `δ = ε²`; no bound `|√x - √y| ≤ C|x - y|` holds. -/
theorem ex_square_root :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |√x - √y| ≤ √|x - y|) ∧
    (∀ ε > 0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x - y| < ε ^ 2 →
      |√x - √y| < ε) ∧
    ¬ ∃ C, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |√x - √y| ≤ C * |x - y| := by
  have h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |√x - √y| ≤ √|x - y| := by
    intro x y hx hy
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hy
    have h3 := Real.sqrt_nonneg x
    have h4 := Real.sqrt_nonneg y
    have h5 : x - y = (√x - √y) * (√x + √y) := by ring_nf; rw [h1, h2]
    have h6 : |√x - √y| ≤ √x + √y := by
      rw [abs_le]; constructor <;> linarith
    rw [h5, abs_mul, abs_of_nonneg (add_nonneg h3 h4), sq]
    exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
  refine ⟨h, fun ε hε x y hx hy hxy => ?_, ?_⟩
  · refine (h x y hx hy).trans_lt ?_
    rwa [Real.sqrt_lt' hε]
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
    have h1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have h2 : C < n := (le_max_left _ _).trans_lt hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 := hC ((1 / n) ^ 2) 0 (by positivity) le_rfl
    rw [Real.sqrt_sq (by positivity), Real.sqrt_zero, sub_zero, sub_zero,
      abs_of_pos (by positivity), abs_of_pos (by positivity)] at h3
    have h4 : (0 : ℝ) < 1 / n := by positivity
    have h5 : (n : ℝ) * (1 / n) = 1 := by field_simp
    have h6 : 1 ≤ C * (1 / n) := by
      refine le_of_mul_le_mul_right ?_ h4
      rw [one_mul, mul_assoc, ← sq]
      exact h3
    have h7 := mul_le_mul_of_nonneg_left h6 hn0.le
    rw [show (n : ℝ) * (C * (1 / n)) = C * (n * (1 / n)) by ring, h5] at h7
    linarith

end IntroLimits
