import SpaceLean.Linking

/-!
# Closed ribbons: the theorem of Călugăreanu, White and Fuller

Lesson `dna_ribbons_linking`, §2 and §4. A closed ribbon `(X, U)` is a closed curve `X` of class
`C²` without self-crossings, parametrized by its length, with a field `U` of unit vectors
perpendicular to it. Its other edge is `X + ε U`. The file proves that for every small `ε > 0`

  `Lk (X, X + ε U) = Tw (X, U) + Wr (X)`   (`Ribbon.calugareanu`).

The proof follows the double integral of Gauss while `ε → 0`. By `Linking.linking_integer` and the
continuity in `ε` its value does not depend on `ε`. The integrand splits into two parts. The first
one is bounded and tends to the integrand of the writhe (`Closed.tendsto_partA`). The second one
concentrates on the diagonal: in the variable `σ = x/ε` it tends to
`(-σ k + ω)/(1 + σ²)^{3/2}` (`Closed.tendsto_lens`), the odd term cancels, the integral over `σ` is
`2ω` (`integral_lens`), and the integral over the axis is `4π` times the twist
(`Closed.tendsto_partB`).

Then the examples of the lesson: plane curves and curves on a sphere have no writhe
(`writhe_planar`, `writhe_sphere`), the ring with `n` turns (`twisted_ring`), scale and mirror
(`writhe_scale`, `linking_mirror`), the Frenet ribbon (`twist_frenet`), the closed elastic rod
(`even_twist`, `rod_energy`), Greenhill's formula (`greenhill`) and the numbers for DNA
(`dna_numbers`).
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace Ribbon

open Linking

/-- A closed ribbon: the axis `X` is a closed curve of class `C²`, parametrized by its length and
without self-crossings; `U` is a field of unit vectors of class `C¹`, perpendicular to the axis,
that returns to itself. -/
structure Closed (X U : ℝ → E3) (L : ℝ) : Prop where
  axis : ContDiff ℝ 2 X
  field : ContDiff ℝ 1 U
  arc : ∀ s, ‖deriv X s‖ = 1
  unit : ∀ s, ‖U s‖ = 1
  perp : ∀ s, inner ℝ (deriv X s) (U s) = 0
  axis_closed : ∀ s, X (s + L) = X s
  field_closed : ∀ s, U (s + L) = U s
  simple : ∀ s t, X s = X t → ∃ k : ℤ, t = s + k * L

/-- The twist `(1/2π) ∮ (T × U) · U' ds`. -/
noncomputable def twist (X U : ℝ → E3) (L : ℝ) : ℝ :=
  1 / (2 * π) * ∫ s in (0 : ℝ)..L, triple (deriv X s) (U s) (deriv U s)

/-- The writhe: Gauss's integral of the axis with itself. -/
noncomputable def writhe (X : ℝ → E3) (L : ℝ) : ℝ := Lk X X L L

variable {X U : ℝ → E3} {L : ℝ}

theorem Closed.deriv_closed (h : Closed X U L) (s : ℝ) : deriv X (s + L) = deriv X s := by
  have := deriv_comp_add_const X L s
  rw [show (fun x => X (x + L)) = X from funext h.axis_closed] at this
  exact this.symm

theorem Closed.contDiff_deriv (h : Closed X U L) : ContDiff ℝ 1 (deriv X) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (by exact_mod_cast h.axis)).2.2

theorem Closed.hasDerivAt (h : Closed X U L) (s : ℝ) : HasDerivAt X (deriv X s) s :=
  ((h.axis.differentiable two_ne_zero) s).hasDerivAt

/-- The second derivative of the axis and the derivative of the field are bounded. -/
theorem Closed.bounds (h : Closed X U L) (hL : 0 < L) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|) ∧ ∀ s, ‖deriv U s‖ ≤ M := by
  have c1 : Continuous fun s => ‖deriv (deriv X) s‖ :=
    (h.contDiff_deriv.continuous_deriv le_rfl).norm
  have c2 : Continuous fun s => ‖deriv U s‖ := (h.field.continuous_deriv le_rfl).norm
  have p1 : Function.Periodic (fun s => ‖deriv (deriv X) s‖) L := by
    intro s
    have := deriv_comp_add_const (deriv X) L s
    rw [show (fun x => deriv X (x + L)) = deriv X from funext h.deriv_closed] at this
    simp only [this]
  have p2 : Function.Periodic (fun s => ‖deriv U s‖) L := by
    intro s
    have := deriv_comp_add_const U L s
    rw [show (fun x => U (x + L)) = U from funext h.field_closed] at this
    simp only [this]
  obtain ⟨M1, h1⟩ := isCompact_Icc.bddAbove_image (c1.continuousOn (s := Icc 0 L))
  obtain ⟨M2, h2⟩ := isCompact_Icc.bddAbove_image (c2.continuousOn (s := Icc 0 L))
  have b1 : ∀ s, ‖deriv (deriv X) s‖ ≤ M1 := by
    intro s
    obtain ⟨s', hs', e⟩ := p1.exists_mem_Ico₀ hL s
    rw [e]
    exact h1 (mem_image_of_mem _ (Ico_subset_Icc_self hs'))
  have b2 : ∀ s, ‖deriv U s‖ ≤ M2 := by
    intro s
    obtain ⟨s', hs', e⟩ := p2.exists_mem_Ico₀ hL s
    rw [e]
    exact h2 (mem_image_of_mem _ (Ico_subset_Icc_self hs'))
  refine ⟨max 1 (max M1 M2), le_max_left _ _, fun s t => ?_, fun s => (b2 s).trans
    ((le_max_right _ _).trans (le_max_right _ _))⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv X) (C := M1)
    (s := univ) (x := t) (y := s) (fun x _ => (h.contDiff_deriv.differentiable one_ne_zero) x)
    (fun x _ => b1 x) convex_univ (mem_univ _) (mem_univ _)
  refine this.trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)

/-- The axis leaves its tangent slowly. -/
theorem Closed.taylor (h : Closed X U L) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|) (t x : ℝ) :
    ‖X (t + x) - X t - x • deriv X t‖ ≤ M * x ^ 2 := by
  have hd : ∀ y, HasDerivAt (fun y => X (t + y) - y • deriv X t)
      (deriv X (t + y) - deriv X t) y := by
    intro y
    have h1 : HasDerivAt (fun y => X (t + y)) (deriv X (t + y)) y :=
      (h.hasDerivAt (t + y)).comp_const_add t y
    have h2 : HasDerivAt (fun y => y • deriv X t) (deriv X t) y := by
      simpa using (hasDerivAt_id y).smul_const (deriv X t)
    exact h1.sub h2
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun y => X (t + y) - y • deriv X t) (f' := fun y => deriv X (t + y) - deriv X t)
    (s := uIcc 0 x) (C := M * |x|) (x := 0) (y := x) (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => by
      refine (hM _ _).trans ?_
      rw [add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      have := abs_sub_left_of_mem_uIcc hy
      simpa using this) (convex_uIcc 0 x) left_mem_uIcc right_mem_uIcc
  simp only [add_zero, zero_smul, sub_zero, Real.norm_eq_abs] at this
  rw [sub_right_comm]
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ← sq, sq_abs]

/-- The length of `x T - ε U`. -/
theorem Closed.norm_frame (h : Closed X U L) (t x ε : ℝ) :
    ‖x • deriv X t - ε • U t‖ = √(x ^ 2 + ε ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (x • deriv X t - ε • U t))]
  congr 1
  rw [norm_sub_sq_real, norm_smul, norm_smul, h.arc, h.unit, inner_smul_left, inner_smul_right,
    h.perp]
  simp

/-- Two points of the axis at a distance between `δ` and `L/2` along the axis are at least `m`
apart. -/
theorem Closed.apart (h : Closed X U L) (hL : 0 < L) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ t x : ℝ, |x| ≤ L / 2 → δ ≤ |x| → m ≤ ‖X (t + x) - X t‖ := by
  have hpos : ∀ t x : ℝ, |x| ≤ L / 2 → δ ≤ |x| → 0 < ‖X (t + x) - X t‖ := by
    intro t x h1 h2
    rw [norm_pos_iff, sub_ne_zero]
    intro he
    obtain ⟨k, hk⟩ := h.simple _ _ he
    have hkx : (k : ℝ) * L = -x := by linarith
    have h3 : |(k : ℝ)| * L ≤ L / 2 := by
      have : |(k : ℝ) * L| = |x| := by rw [hkx, abs_neg]
      rw [abs_mul, abs_of_pos hL] at this
      rw [this]
      exact h1
    have h4 : |(k : ℝ)| < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h5 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.mp this
    rw [h5] at hkx
    simp only [Int.cast_zero, zero_mul] at hkx
    have : x = 0 := by linarith
    rw [this, abs_zero] at h2
    linarith
  have hper : ∀ x, Function.Periodic (fun t => ‖X (t + x) - X t‖) L := by
    intro x t
    simp only [add_right_comm t L x, h.axis_closed]
  have hK : IsCompact ((Icc (0 : ℝ) L) ×ˢ (Icc (-(L / 2)) (L / 2) ∩ {x | δ ≤ |x|})) :=
    isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs))
  have hXc : Continuous X := h.axis.continuous
  have hcD : Continuous fun z : ℝ × ℝ => ‖X (z.1 + z.2) - X z.1‖ :=
    ((hXc.comp (continuous_fst.add continuous_snd)).sub (hXc.comp continuous_fst)).norm
  by_cases hne : ((Icc (0 : ℝ) L) ×ˢ (Icc (-(L / 2)) (L / 2) ∩ {x | δ ≤ |x|})).Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hcD.continuousOn
    refine ⟨‖X (z.1 + z.2) - X z.1‖, hpos _ _ (abs_le.mpr hz.2.1) hz.2.2, fun t x h1 h2 => ?_⟩
    obtain ⟨t', ht', e⟩ := (hper x).exists_mem_Ico₀ hL t
    rw [e]
    exact isMinOn_iff.mp hmin (t', x) (mk_mem_prod (Ico_subset_Icc_self ht') ⟨abs_le.mp h1, h2⟩)
  · refine ⟨1, one_pos, fun t x h1 h2 => ?_⟩
    exact absurd ⟨(0, x), mk_mem_prod ⟨le_rfl, hL.le⟩ ⟨abs_le.mp h1, h2⟩⟩ hne

/-- **The other edge stays away from the axis.** For a small width `ε` the distance between the
point `X (t + x)` of the axis and the point `X t + ε U t` of the edge is at least a fixed part of
`√(x² + ε²)`. -/
theorem Closed.far (h : Closed X U L) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖ := by
  obtain ⟨M, hM1, hM, -⟩ := h.bounds hL
  have hM0 : 0 < M := by linarith
  set δ := 1 / (2 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨m, hm0, hm⟩ := h.apart hL hδ0
  set K := √((L / 2) ^ 2 + (m / 2) ^ 2) with hKdef
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min (1 / 2) (m / 2 / K), lt_min (by norm_num) (by positivity), m / 2, by positivity,
    fun t x ε hx hε hε1 => ?_⟩
  have hρ : 0 ≤ √(x ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
  rcases le_total |x| δ with hnear | hfar
  · -- near the diagonal
    have h1 := h.taylor hM0.le hM t x
    have h2 := h.norm_frame t x ε
    have h3 : ‖x • deriv X t - ε • U t‖ ≤
        ‖X (t + x) - X t - ε • U t‖ + ‖X (t + x) - X t - x • deriv X t‖ := by
      have e : x • deriv X t - ε • U t =
          (X (t + x) - X t - ε • U t) - (X (t + x) - X t - x • deriv X t) := by abel
      rw [e]
      exact norm_sub_le _ _
    have h4 : |x| ≤ √(x ^ 2 + ε ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      nlinarith [sq_nonneg ε]
    have h5 : M * x ^ 2 ≤ 1 / 2 * √(x ^ 2 + ε ^ 2) := by
      have h6 : M * |x| ≤ 1 / 2 := by
        calc M * |x| ≤ M * δ := mul_le_mul_of_nonneg_left hnear hM0.le
          _ = 1 / 2 := by rw [hδ]; field_simp
      calc M * x ^ 2 = (M * |x|) * |x| := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ 1 / 2 * √(x ^ 2 + ε ^ 2) := mul_le_mul h6 h4 (abs_nonneg _) (by norm_num)
    have h7 : min (1 / 2) (m / 2 / K) * √(x ^ 2 + ε ^ 2) ≤ 1 / 2 * √(x ^ 2 + ε ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hρ
    rw [h2] at h3
    linarith
  · -- far from the diagonal
    have h1 := hm t x hx hfar
    have h2 : ‖X (t + x) - X t‖ ≤ ‖X (t + x) - X t - ε • U t‖ + ε := by
      have : ‖ε • U t‖ = ε := by rw [norm_smul, h.unit, mul_one, Real.norm_of_nonneg hε]
      calc ‖X (t + x) - X t‖ = ‖(X (t + x) - X t - ε • U t) + ε • U t‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ = _ := by rw [this]
    have h3 : √(x ^ 2 + ε ^ 2) ≤ K := by
      apply Real.sqrt_le_sqrt
      have : x ^ 2 ≤ (L / 2) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have : ε ^ 2 ≤ (m / 2) ^ 2 := pow_le_pow_left₀ hε hε1 2
      linarith
    calc min (1 / 2) (m / 2 / K) * √(x ^ 2 + ε ^ 2) ≤ m / 2 / K * K :=
          mul_le_mul (min_le_right _ _) h3 hρ (by positivity)
      _ = m / 2 := by field_simp
      _ ≤ _ := by linarith

/-- The other edge of the ribbon. -/
noncomputable def edge (X U : ℝ → E3) (ε t : ℝ) : E3 := X t + ε • U t

/-- The part of Gauss's integrand that tends to the integrand of the writhe. -/
noncomputable def partA (X U : ℝ → E3) (ε t x : ℝ) : ℝ :=
  triple (X (t + x) - X t) (deriv X (t + x)) (deriv X t) / ‖X (t + x) - X t - ε • U t‖ ^ 3

/-- The part of Gauss's integrand that concentrates on the diagonal and gives the twist. -/
noncomputable def partB (X U : ℝ → E3) (ε t x : ℝ) : ℝ :=
  (-ε * triple (U t) (deriv X (t + x) - deriv X t) (deriv X t) +
    ε * triple (X (t + x) - X t - ε • U t) (deriv X (t + x)) (deriv U t)) /
    ‖X (t + x) - X t - ε • U t‖ ^ 3

theorem Closed.hasDerivAt_edge (h : Closed X U L) (ε t : ℝ) :
    HasDerivAt (edge X U ε) (deriv X t + ε • deriv U t) t :=
  (h.hasDerivAt t).add
    ((((h.field.differentiable one_ne_zero) t).hasDerivAt).const_smul ε)

theorem Closed.gauss_split (h : Closed X U L) (ε t x : ℝ) :
    gauss (edge X U ε) X t (t + x) = partA X U ε t x + partB X U ε t x := by
  have e : edge X U ε t - X (t + x) = -(X (t + x) - X t - ε • U t) := by
    simp only [edge]
    abel
  rw [gauss, (h.hasDerivAt_edge ε t).deriv, e, norm_neg, partA, partB, ← add_div]
  congr 1
  simp only [triple, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Closed.axis_int (h : Closed X U L) (k : ℤ) (t : ℝ) : X (t + k * L) = X t := by
  have : Function.Periodic X L := h.axis_closed
  exact this.int_mul k t

/-- The other edge of a narrow ribbon does not meet the axis. -/
theorem Closed.disjoint (h : Closed X U L) (hL : 0 < L) {c ε₀ : ℝ} (hc : 0 < c)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ ε₀)
    (t x : ℝ) : X (t + x) - X t - ε • U t ≠ 0 := by
  -- reduce `x` to the interval `[-L/2, L/2]`
  obtain ⟨x', hx', k, hk⟩ : ∃ x' : ℝ, |x'| ≤ L / 2 ∧ ∃ k : ℤ, x = x' + k * L := by
    refine ⟨toIocMod hL (-(L / 2)) x, ?_, toIocDiv hL (-(L / 2)) x, ?_⟩
    · have := toIocMod_mem_Ioc hL (-(L / 2)) x
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    · have := toIocMod_add_toIocDiv_zsmul hL (-(L / 2)) x
      rw [zsmul_eq_mul] at this
      exact this.symm
  have e : X (t + x) = X (t + x') := by
    rw [hk, ← add_assoc, h.axis_int]
  have h1 := hfar t x' ε hx' hε.le hε1
  have h2 : 0 < √(x' ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < c * √(x' ^ 2 + ε ^ 2) := by positivity
  rw [e]
  exact norm_pos_iff.mp (h3.trans_le h1)

theorem Closed.continuous_gap (h : Closed X U L) (ε : ℝ) :
    Continuous fun z : ℝ × ℝ => X (z.1 + z.2) - X z.1 - ε • U z.1 := by
  have h1 := h.axis.continuous
  have h2 := h.field.continuous
  exact ((h1.comp (continuous_fst.add continuous_snd)).sub (h1.comp continuous_fst)).sub
    ((h2.comp continuous_fst).const_smul ε)

theorem Closed.continuous_partA (h : Closed X U L) {ε : ℝ}
    (h0 : ∀ t x : ℝ, X (t + x) - X t - ε • U t ≠ 0) :
    Continuous fun z : ℝ × ℝ => partA X U ε z.1 z.2 := by
  have h1 := h.axis.continuous
  have h3 := h.contDiff_deriv.continuous
  have c1 : Continuous fun z : ℝ × ℝ => X (z.1 + z.2) - X z.1 :=
    (h1.comp (continuous_fst.add continuous_snd)).sub (h1.comp continuous_fst)
  have c2 : Continuous fun z : ℝ × ℝ => deriv X (z.1 + z.2) :=
    h3.comp (continuous_fst.add continuous_snd)
  have c3 : Continuous fun z : ℝ × ℝ => deriv X z.1 := h3.comp continuous_fst
  have c4 := continuous_triple.comp (c1.prodMk (c2.prodMk c3))
  exact c4.div ((h.continuous_gap ε).norm.pow 3) fun z =>
    pow_ne_zero 3 (norm_ne_zero_iff.mpr (h0 z.1 z.2))

theorem Closed.continuous_partB (h : Closed X U L) {ε : ℝ}
    (h0 : ∀ t x : ℝ, X (t + x) - X t - ε • U t ≠ 0) :
    Continuous fun z : ℝ × ℝ => partB X U ε z.1 z.2 := by
  have h2 := h.field.continuous
  have h3 := h.contDiff_deriv.continuous
  have h4 := h.field.continuous_deriv le_rfl
  have c1 : Continuous fun z : ℝ × ℝ => U z.1 := h2.comp continuous_fst
  have c2 : Continuous fun z : ℝ × ℝ => deriv X (z.1 + z.2) :=
    h3.comp (continuous_fst.add continuous_snd)
  have c3 : Continuous fun z : ℝ × ℝ => deriv X z.1 := h3.comp continuous_fst
  have c4 : Continuous fun z : ℝ × ℝ => deriv U z.1 := h4.comp continuous_fst
  have c5 := continuous_triple.comp (c1.prodMk ((c2.sub c3).prodMk c3))
  have c6 := continuous_triple.comp ((h.continuous_gap ε).prodMk (c2.prodMk c4))
  exact ((continuous_const.mul c5).add (continuous_const.mul c6)).div
    ((h.continuous_gap ε).norm.pow 3) fun z =>
    pow_ne_zero 3 (norm_ne_zero_iff.mpr (h0 z.1 z.2))

/-- The first part is bounded, near the diagonal too. -/
theorem Closed.partA_bound (h : Closed X U L) {c ε₀ M : ℝ} (hc : 0 < c) (hM0 : 0 ≤ M)
    (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ ε₀)
    (t : ℝ) {x : ℝ} (hx : |x| ≤ L / 2) : ‖partA X U ε t x‖ ≤ M ^ 2 / c ^ 3 := by
  have e : triple (X (t + x) - X t) (deriv X (t + x)) (deriv X t) =
      triple (X (t + x) - X t - x • deriv X t) (deriv X (t + x) - deriv X t) (deriv X t) := by
    simp only [triple, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h1 : |triple (X (t + x) - X t) (deriv X (t + x)) (deriv X t)| ≤ M ^ 2 * |x| ^ 3 := by
    rw [e]
    refine (triple_abs_le _ _ _).trans ?_
    rw [h.arc, mul_one]
    have a1 := h.taylor hM0 hM t x
    have a2 := hM (t + x) t
    rw [add_sub_cancel_left] at a2
    calc _ ≤ (M * x ^ 2) * (M * |x|) := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = M ^ 2 * |x| ^ 3 := by rw [← sq_abs x]; ring
  have h2 : c * |x| ≤ ‖X (t + x) - X t - ε • U t‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hfar t x ε hx hε hε1)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg ε]
  rw [partA, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ ‖X (t + x) - X t - ε • U t‖ ^ 3)]
  rcases eq_or_ne x 0 with rfl | hx0
  · have : |triple (X (t + 0) - X t) (deriv X (t + 0)) (deriv X t)| = 0 := by
      refine le_antisymm (h1.trans (by simp)) (abs_nonneg _)
    rw [this, zero_div]
    positivity
  · have hx1 : 0 < |x| := abs_pos.mpr hx0
    have h3 : (c * |x|) ^ 3 ≤ ‖X (t + x) - X t - ε • U t‖ ^ 3 :=
      pow_le_pow_left₀ (by positivity) h2 3
    calc _ ≤ M ^ 2 * |x| ^ 3 / (c * |x|) ^ 3 :=
          div_le_div₀ (by positivity) h1 (by positivity) h3
      _ = M ^ 2 / c ^ 3 := by field_simp

/-- The integral of the first part tends to the integral of the writhe. -/
theorem Closed.tendsto_partA (h : Closed X U L) (hL : 0 < L) {c ε₀ M : ℝ} (hc : 0 < c)
    (hε₀ : 0 < ε₀) (hM0 : 0 ≤ M) (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) :
    Tendsto (fun ε => ∫ t in (0 : ℝ)..L, ∫ x in (-(L / 2))..(L / 2), partA X U ε t x) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..L, ∫ x in (-(L / 2))..(L / 2), partA X U 0 t x)) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε₀ := Ioc_mem_nhdsGT hε₀
  have hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous fun z : ℝ × ℝ => partA X U ε z.1 z.2 := by
    filter_upwards [hev] with ε hε
    exact h.continuous_partA (h.disjoint hL hc hfar hε.1 hε.2)
  have hmem : ∀ x ∈ uIoc (-(L / 2)) (L / 2), |x| ≤ L / 2 := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    exact abs_le.mpr ⟨hx.1.le, hx.2⟩
  have hin : ∀ t, Tendsto (fun ε => ∫ x in (-(L / 2))..(L / 2), partA X U ε t x) (𝓝[>] 0)
      (𝓝 (∫ x in (-(L / 2))..(L / 2), partA X U 0 t x)) := by
    intro t
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M ^ 2 / c ^ 3) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hcont] with ε hc
      exact (hc.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).aestronglyMeasurable
    · filter_upwards [hev] with ε hε
      exact ae_of_all _ fun x hx => h.partA_bound hc hM0 hM hfar hε.1.le hε.2 t (hmem x hx)
    · have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hx0 hx
      have h0 : X (t + x) - X t - (0 : ℝ) • U t ≠ 0 := by
        have h1 := hfar t x 0 (hmem x hx) le_rfl hε₀.le
        have h2 : 0 < c * √(x ^ 2 + 0 ^ 2) := mul_pos hc (Real.sqrt_pos.mpr (by positivity))
        exact norm_pos_iff.mp (h2.trans_le h1)
      have g : Continuous fun ε : ℝ => ‖X (t + x) - X t - ε • U t‖ ^ 3 :=
        (continuous_const.sub (continuous_id.smul continuous_const)).norm.pow 3
      have hct : ContinuousAt (fun ε : ℝ => partA X U ε t x) 0 :=
        continuousAt_const.div g.continuousAt (pow_ne_zero 3 (norm_ne_zero_iff.mpr h0))
      exact hct.tendsto.mono_left nhdsWithin_le_nhds
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M ^ 2 / c ^ 3 * |L / 2 - -(L / 2)|) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hcont] with ε hc
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc
      _ _).aestronglyMeasurable
  · filter_upwards [hev] with ε hε
    exact ae_of_all _ fun t _ => intervalIntegral.norm_integral_le_of_norm_le_const
      fun x hx => h.partA_bound hc hM0 hM hfar hε.1.le hε.2 t (hmem x hx)
  · exact ae_of_all _ fun t _ => hin t

/-- The limit of the second part under the microscope `x = εσ`. -/
noncomputable def lens (X U : ℝ → E3) (t σ : ℝ) : ℝ :=
  (-σ * triple (U t) (deriv (deriv X) t) (deriv X t) + triple (deriv X t) (U t) (deriv U t)) /
    √(1 + σ ^ 2) ^ 3

theorem hasDerivAt_lens (k w σ : ℝ) :
    HasDerivAt (fun σ => k / √(1 + σ ^ 2) + w * (σ / √(1 + σ ^ 2)))
      ((-σ * k + w) / √(1 + σ ^ 2) ^ 3) σ := by
  have h0 : 0 < 1 + σ ^ 2 := by positivity
  have h1 : HasDerivAt (fun σ : ℝ => √(1 + σ ^ 2)) (2 * σ / (2 * √(1 + σ ^ 2))) σ := by
    refine HasDerivAt.sqrt ?_ h0.ne'
    simpa using ((hasDerivAt_id σ).pow 2).const_add 1
  have hr : √(1 + σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have hr2 : √(1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt h0.le
  have h2 := ((hasDerivAt_const σ k).div h1 hr).add
    (((hasDerivAt_id σ).div h1 hr).const_mul w)
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  rw [hr2]
  ring

theorem tendsto_div_sqrt_atTop : Tendsto (fun σ : ℝ => σ / √(1 + σ ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun σ : ℝ => (√(σ⁻¹ ^ 2 + 1))⁻¹) atTop (𝓝 1) := by
    have h2 : Tendsto (fun σ : ℝ => (√(σ⁻¹ ^ 2 + 1))⁻¹) atTop (𝓝 ((√(0 ^ 2 + 1))⁻¹)) := by
      refine Tendsto.inv₀ ?_ (by simp)
      exact (Real.continuous_sqrt.tendsto _).comp ((tendsto_inv_atTop_zero.pow 2).add_const 1)
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have e : √(1 + σ ^ 2) = σ * √(σ⁻¹ ^ 2 + 1) := by
    rw [← Real.sqrt_sq hσ.le, ← Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    congr 1
    field_simp
  rw [e]
  have : √(σ⁻¹ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

theorem tendsto_one_div_sqrt_atTop :
    Tendsto (fun σ : ℝ => 1 / √(1 + σ ^ 2)) atTop (𝓝 0) := by
  have h1 := tendsto_div_sqrt_atTop.mul tendsto_inv_atTop_zero
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  field_simp

theorem integrable_lens (k w : ℝ) :
    Integrable fun σ : ℝ => (-σ * k + w) / √(1 + σ ^ 2) ^ 3 := by
  have hb : Integrable fun σ : ℝ => (|k| + |w|) * (1 + σ ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  refine hb.mono' ?_ (ae_of_all _ fun σ => ?_)
  · have hc : Continuous fun σ : ℝ => (-σ * k + w) / √(1 + σ ^ 2) ^ 3 := by
      have c1 : Continuous fun σ : ℝ => -σ * k + w := by fun_prop
      have c2 : Continuous fun σ : ℝ => √(1 + σ ^ 2) ^ 3 := by fun_prop
      exact c1.div c2 fun σ => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hc.aestronglyMeasurable
  · have h0 : 0 < 1 + σ ^ 2 := by positivity
    have hr : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.mpr h0
    have hr2 : √(1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt h0.le
    have h1 : |σ| ≤ √(1 + σ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      linarith
    have h2 : 1 ≤ √(1 + σ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg σ]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr 3), div_le_iff₀ (pow_pos hr 3)]
    have e : (|k| + |w|) * (1 + σ ^ 2)⁻¹ * √(1 + σ ^ 2) ^ 3 = (|k| + |w|) * √(1 + σ ^ 2) := by
      have e3 : √(1 + σ ^ 2) ^ 3 = √(1 + σ ^ 2) ^ 2 * √(1 + σ ^ 2) := by ring
      rw [e3, hr2]
      field_simp
    rw [e]
    calc |-σ * k + w| ≤ |-σ * k| + |w| := abs_add_le _ _
      _ = |σ| * |k| + |w| := by rw [abs_mul, abs_neg]
      _ ≤ (|k| + |w|) * √(1 + σ ^ 2) := by
        nlinarith [abs_nonneg k, abs_nonneg w, mul_le_mul_of_nonneg_right h1 (abs_nonneg k),
          mul_le_mul_of_nonneg_right h2 (abs_nonneg w)]

/-- **The integral under the microscope**: the odd part cancels, and `∫ dσ/(1 + σ²)^{3/2} = 2`. -/
theorem integral_lens (k w : ℝ) :
    ∫ σ : ℝ, (-σ * k + w) / √(1 + σ ^ 2) ^ 3 = 2 * w := by
  have hsym : ∀ σ : ℝ, √(1 + (-σ) ^ 2) = √(1 + σ ^ 2) := fun σ => by rw [neg_sq]
  have h1 : Tendsto (fun σ : ℝ => k / √(1 + σ ^ 2) + w * (σ / √(1 + σ ^ 2))) atTop
      (𝓝 (k * 0 + w * 1)) := by
    refine Tendsto.add ?_ (tendsto_div_sqrt_atTop.const_mul w)
    refine (tendsto_one_div_sqrt_atTop.const_mul k).congr fun σ => ?_
    ring
  have h2 : Tendsto (fun σ : ℝ => k / √(1 + σ ^ 2) + w * (σ / √(1 + σ ^ 2))) atBot
      (𝓝 (k * 0 + w * (-1))) := by
    have h3 : Tendsto (fun σ : ℝ => k / √(1 + σ ^ 2) + w * (-(σ / √(1 + σ ^ 2)))) atTop
        (𝓝 (k * 0 + w * (-1))) := by
      refine Tendsto.add ?_ (tendsto_div_sqrt_atTop.neg.const_mul w)
      refine (tendsto_one_div_sqrt_atTop.const_mul k).congr fun σ => ?_
      ring
    refine (h3.comp tendsto_neg_atBot_atTop).congr fun σ => ?_
    simp only [Function.comp, hsym]
    ring
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_lens k w) (integrable_lens k w) h2 h1]
  ring

/-- The second part under the microscope is dominated by `C/(1 + σ²)`. -/
theorem Closed.partB_bound (h : Closed X U L) {c ε₀ M : ℝ} (hc : 0 < c) (hM0 : 0 ≤ M)
    (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|) (hM' : ∀ s, ‖deriv U s‖ ≤ M)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ ε₀)
    (t : ℝ) {σ : ℝ} (hσ : |ε * σ| ≤ L / 2) :
    ‖ε * partB X U ε t (ε * σ)‖ ≤ (M / c ^ 3 + M / c ^ 2) * (1 + σ ^ 2)⁻¹ := by
  have h1 := hfar t (ε * σ) ε hσ hε.le hε1
  have hρ0 : 0 < 1 + σ ^ 2 := by positivity
  have e1 : √((ε * σ) ^ 2 + ε ^ 2) = ε * √(1 + σ ^ 2) := by
    rw [show (ε * σ) ^ 2 + ε ^ 2 = ε ^ 2 * (1 + σ ^ 2) by ring, Real.sqrt_mul (sq_nonneg ε),
      Real.sqrt_sq hε.le]
  rw [e1] at h1
  have hρ : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.mpr hρ0
  have hρ2 : √(1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt hρ0.le
  have hσρ : |σ| ≤ √(1 + σ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  have a1 : |triple (U t) (deriv X (t + ε * σ) - deriv X t) (deriv X t)| ≤
      M * (ε * √(1 + σ ^ 2)) := by
    refine (triple_abs_le _ _ _).trans ?_
    rw [h.unit, h.arc, one_mul, mul_one]
    refine (hM _ _).trans ?_
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσρ hε.le) hM0
  have a2 : |triple (X (t + ε * σ) - X t - ε • U t) (deriv X (t + ε * σ)) (deriv U t)| ≤
      ‖X (t + ε * σ) - X t - ε • U t‖ * M := by
    refine (triple_abs_le _ _ _).trans ?_
    rw [h.arc, mul_one]
    exact mul_le_mul_of_nonneg_left (hM' t) (norm_nonneg _)
  rw [partB]
  generalize ‖X (t + ε * σ) - X t - ε • U t‖ = r at *
  generalize triple (U t) (deriv X (t + ε * σ) - deriv X t) (deriv X t) = A at *
  generalize triple (X (t + ε * σ) - X t - ε • U t) (deriv X (t + ε * σ)) (deriv U t) = B at *
  generalize √(1 + σ ^ 2) = ρ at *
  rw [← hρ2]
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  have hcr : c * (ε * ρ) ≤ r := h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε, abs_div, abs_of_pos (pow_pos hr 3)]
  have b1 : |-ε * A + ε * B| ≤ ε * (M * (ε * ρ)) + ε * (r * M) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε]
    exact add_le_add (mul_le_mul_of_nonneg_left a1 hε.le) (mul_le_mul_of_nonneg_left a2 hε.le)
  have q : 0 < c * (ε * ρ) := by positivity
  have c1 : ε * (M * (ε * ρ)) / r ^ 3 ≤ ε * (M * (ε * ρ)) / (c * (ε * ρ)) ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos q 3) (pow_le_pow_left₀ q.le hcr 3)
  have c2 : ε * (r * M) / r ^ 3 ≤ ε * M / (c * (ε * ρ)) ^ 2 := by
    have e2 : ε * (r * M) / r ^ 3 = ε * M / r ^ 2 := by field_simp
    rw [e2]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos q 2) (pow_le_pow_left₀ q.le hcr 2)
  calc ε * (|-ε * A + ε * B| / r ^ 3)
      ≤ ε * ((ε * (M * (ε * ρ)) + ε * (r * M)) / r ^ 3) := by gcongr
    _ = ε * (ε * (M * (ε * ρ)) / r ^ 3 + ε * (r * M) / r ^ 3) := by rw [add_div]
    _ ≤ ε * (ε * (M * (ε * ρ)) / (c * (ε * ρ)) ^ 3 + ε * M / (c * (ε * ρ)) ^ 2) := by gcongr
    _ = (M / c ^ 3 + M / c ^ 2) * (ρ ^ 2)⁻¹ := by field_simp

theorem slope_line {f : ℝ → E3} {f' : E3} {t : ℝ} (hf : HasDerivAt f f' t) (σ : ℝ) :
    Tendsto (fun ε : ℝ => ε⁻¹ • (f (t + ε * σ) - f t)) (𝓝[>] 0) (𝓝 (σ • f')) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hl : HasDerivAt (fun ε : ℝ => t + ε * σ) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add t
  have hf0 : HasDerivAt f f' ((fun ε : ℝ => t + ε * σ) 0) := by
    simpa using hf
  have d := HasDerivAt.scomp (0 : ℝ) hf0 hl
  have s1 := (hasDerivAt_iff_tendsto_slope_zero.mp d).mono_left hle
  simpa [Function.comp_def] using s1

/-- The second part, written with difference quotients. -/
theorem microscope (X U : ℝ → E3) {ε : ℝ} (hε : 0 < ε) (t σ : ℝ) :
    ε * partB X U ε t (ε * σ) =
      (-triple (U t) (ε⁻¹ • (deriv X (t + ε * σ) - deriv X t)) (deriv X t) +
        triple (ε⁻¹ • (X (t + ε * σ) - X t) - U t) (deriv X (t + ε * σ)) (deriv U t)) /
        ‖ε⁻¹ • (X (t + ε * σ) - X t) - U t‖ ^ 3 := by
  have e5 : ε⁻¹ • (X (t + ε * σ) - X t) - U t = ε⁻¹ • (X (t + ε * σ) - X t - ε • U t) := by
    rw [smul_sub ε⁻¹ (X (t + ε * σ) - X t), inv_smul_smul₀ hε.ne']
  rw [partB, e5, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
  generalize X (t + ε * σ) - X t - ε • U t = d
  generalize deriv X (t + ε * σ) = T'
  generalize deriv X t = T
  generalize deriv U t = V
  generalize U t = u
  have e6 : triple u (ε⁻¹ • (T' - T)) T = ε⁻¹ * triple u (T' - T) T := by
    simp only [triple, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e7 : triple (ε⁻¹ • d) T' V = ε⁻¹ * triple d T' V := by
    simp only [triple, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e6, e7]
  rcases eq_or_ne ‖d‖ 0 with hd | hd
  · rw [hd]
    simp
  · field_simp

/-- The second part under the microscope has the limit `lens`. -/
theorem Closed.tendsto_lens (h : Closed X U L) (t σ : ℝ) :
    Tendsto (fun ε => ε * partB X U ε t (ε * σ)) (𝓝[>] 0) (𝓝 (lens X U t σ)) := by
  have s1 := slope_line (h.hasDerivAt t) σ
  have s2 := slope_line ((h.contDiff_deriv.differentiable one_ne_zero) t).hasDerivAt σ
  have s3 : Tendsto (fun ε : ℝ => deriv X (t + ε * σ)) (𝓝[>] 0) (𝓝 (deriv X t)) := by
    have hc : Continuous fun ε : ℝ => deriv X (t + ε * σ) :=
      h.contDiff_deriv.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have s4 : Tendsto (fun ε : ℝ => ε⁻¹ • (X (t + ε * σ) - X t) - U t) (𝓝[>] 0)
      (𝓝 (σ • deriv X t - U t)) := s1.sub_const _
  have t1 := (continuous_triple.tendsto _).comp ((tendsto_const_nhds (x := U t)).prodMk_nhds
    (s2.prodMk_nhds (tendsto_const_nhds (x := deriv X t))))
  have t2 := (continuous_triple.tendsto _).comp (s4.prodMk_nhds
    (s3.prodMk_nhds (tendsto_const_nhds (x := deriv U t))))
  have hn : ‖σ • deriv X t - U t‖ = √(1 + σ ^ 2) := by
    have := h.norm_frame t σ 1
    rw [one_smul] at this
    rw [this, one_pow, add_comm]
  have hn0 : ‖σ • deriv X t - U t‖ ^ 3 ≠ 0 := by
    rw [hn]
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have t3 := (t1.neg.add t2).div (s4.norm.pow 3) hn0
  have e : lens X U t σ = (-triple (U t) (σ • deriv (deriv X) t) (deriv X t) +
      triple (σ • deriv X t - U t) (deriv X t) (deriv U t)) / ‖σ • deriv X t - U t‖ ^ 3 := by
    rw [lens, hn]
    congr 1
    simp only [triple, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine t3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (microscope X U hε t σ).symm

attribute [local irreducible] partA partB lens gauss

/-- The integral of the second part over one turn, seen under the microscope `x = εσ`. -/
theorem integral_microscope (X U : ℝ → E3) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ x in (-(L / 2))..(L / 2), partB X U ε t x =
      ∫ σ : ℝ, (Ioc (-(L / 2) / ε) (L / 2 / ε)).indicator
        (fun σ => ε * partB X U ε t (ε * σ)) σ := by
  have hle : -(L / 2) / ε ≤ L / 2 / ε := by
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left,
    mul_div_cancel₀ _ hε.ne', mul_div_cancel₀ _ hε.ne']

theorem Closed.window_bound (h : Closed X U L) {c ε₀ M : ℝ} (hc : 0 < c)
    (hM0 : 0 ≤ M) (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|)
    (hM' : ∀ s, ‖deriv U s‖ ≤ M)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) (t σ : ℝ) :
    ‖(Ioc (-(L / 2) / ε) (L / 2 / ε)).indicator (fun σ => ε * partB X U ε t (ε * σ)) σ‖ ≤
      (M / c ^ 3 + M / c ^ 2) * (1 + σ ^ 2)⁻¹ := by
  by_cases hσ : σ ∈ Ioc (-(L / 2) / ε) (L / 2 / ε)
  · rw [indicator_of_mem hσ]
    refine h.partB_bound hc hM0 hM hM' hfar hε.1 hε.2 t ?_
    rw [abs_le]
    have h1 := (div_lt_iff₀ hε.1).mp hσ.1
    have h2 := (le_div_iff₀ hε.1).mp hσ.2
    constructor <;> linarith
  · rw [indicator_of_notMem hσ, norm_zero]
    positivity

theorem Closed.window_limit (h : Closed X U L) (hL : 0 < L) (t σ : ℝ) :
    Tendsto (fun ε => (Ioc (-(L / 2) / ε) (L / 2 / ε)).indicator
      (fun σ => ε * partB X U ε t (ε * σ)) σ) (𝓝[>] 0) (𝓝 (lens X U t σ)) := by
  refine (h.tendsto_lens t σ).congr' ?_
  have h1 : Tendsto (fun ε : ℝ => ε * |σ|) (𝓝[>] 0) (𝓝 (0 * |σ|)) :=
    (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
  rw [zero_mul] at h1
  filter_upwards [h1.eventually_lt_const (by linarith : (0 : ℝ) < L / 2),
    self_mem_nhdsWithin] with ε h2 h3
  have h3' : (0 : ℝ) < ε := h3
  have h4 : |σ| < L / 2 / ε := by rw [lt_div_iff₀ h3', mul_comm]; exact h2
  have h5 := abs_lt.mp h4
  rw [indicator_of_mem]
  refine ⟨?_, h5.2.le⟩
  rw [neg_div]
  exact h5.1

theorem Closed.tendsto_partB_inner (h : Closed X U L) (hL : 0 < L) {c ε₀ M : ℝ} (hc : 0 < c)
    (hε₀ : 0 < ε₀) (hM0 : 0 ≤ M) (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|)
    (hM' : ∀ s, ‖deriv U s‖ ≤ M)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) (t : ℝ) :
    Tendsto (fun ε => ∫ x in (-(L / 2))..(L / 2), partB X U ε t x) (𝓝[>] 0)
      (𝓝 (2 * triple (deriv X t) (U t) (deriv U t))) := by
  have hlens : ∫ σ : ℝ, lens X U t σ = 2 * triple (deriv X t) (U t) (deriv U t) := by
    simp only [lens]
    exact integral_lens _ _
  rw [← hlens]
  have key : Tendsto (fun ε => ∫ σ : ℝ, (Ioc (-(L / 2) / ε) (L / 2 / ε)).indicator
      (fun σ => ε * partB X U ε t (ε * σ)) σ) (𝓝[>] 0) (𝓝 (∫ σ : ℝ, lens X U t σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun σ => (M / c ^ 3 + M / c ^ 2) * (1 + σ ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ fun σ => h.window_limit hL t σ)
    · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
      have hcB := h.continuous_partB (h.disjoint hL hc hfar hε.1 hε.2)
      have h1 : Continuous fun σ : ℝ => ε * partB X U ε t (ε * σ) :=
        continuous_const.mul (hcB.comp (by fun_prop : Continuous fun σ : ℝ => (t, ε * σ)))
      exact h1.aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
      exact ae_of_all _ fun σ => h.window_bound hc hM0 hM hM' hfar hε t σ
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_microscope X U hL hε t).symm

/-- The integral of the second part tends to `2 ∮ (T × U) · U' ds`. -/
theorem Closed.tendsto_partB (h : Closed X U L) (hL : 0 < L) {c ε₀ M : ℝ} (hc : 0 < c)
    (hε₀ : 0 < ε₀) (hM0 : 0 ≤ M) (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|)
    (hM' : ∀ s, ‖deriv U s‖ ≤ M)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) :
    Tendsto (fun ε => ∫ t in (0 : ℝ)..L, ∫ x in (-(L / 2))..(L / 2), partB X U ε t x) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..L, 2 * triple (deriv X t) (U t) (deriv U t))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∫ σ : ℝ, (M / c ^ 3 + M / c ^ 2) * (1 + σ ^ 2)⁻¹) ?_ ?_ intervalIntegrable_const
    (ae_of_all _ fun t _ => h.tendsto_partB_inner hL hc hε₀ hM0 hM hM' hfar t)
  · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    have hcB := h.continuous_partB (h.disjoint hL hc hfar hε.1 hε.2)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcB
      _ _).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    refine ae_of_all _ fun t _ => ?_
    rw [integral_microscope X U hL hε.1 t]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (ae_of_all _ fun σ => h.window_bound hc hM0 hM hM' hfar hε t σ)

/-- One turn of the inner variable, counted from the point `t`. -/
theorem integral_turn {f : ℝ → ℝ} (hf : Function.Periodic f L) (t : ℝ) :
    ∫ s in (0 : ℝ)..L, f s = ∫ x in (-(L / 2))..(L / 2), f (t + x) := by
  rw [intervalIntegral.integral_comp_add_left]
  have := hf.intervalIntegral_add_eq 0 (t + -(L / 2))
  rw [zero_add] at this
  rw [this]
  congr 1
  ring

theorem Closed.gauss_periodic (h : Closed X U L) (γ : ℝ → E3) (t : ℝ) :
    Function.Periodic (gauss γ X t) L := by
  intro s
  simp only [gauss, h.axis_closed, h.deriv_closed]

theorem gauss_self (X U : ℝ → E3) (t x : ℝ) : gauss X X t (t + x) = partA X U 0 t x := by
  rw [gauss, partA, norm_sub_rev, zero_smul, sub_zero]
  congr 1
  simp only [triple, PiLp.sub_apply]
  ring

/-- **The limit of Gauss's integral.** When the other edge approaches the axis, Gauss's integral
tends to the twist plus the writhe. -/
theorem Closed.tendsto_Lk (h : Closed X U L) (hL : 0 < L) {c ε₀ M : ℝ} (hc : 0 < c)
    (hε₀ : 0 < ε₀) (hM0 : 0 ≤ M) (hM : ∀ s t, ‖deriv X s - deriv X t‖ ≤ M * |s - t|)
    (hM' : ∀ s, ‖deriv U s‖ ≤ M)
    (hfar : ∀ t x ε : ℝ, |x| ≤ L / 2 → 0 ≤ ε → ε ≤ ε₀ →
      c * √(x ^ 2 + ε ^ 2) ≤ ‖X (t + x) - X t - ε • U t‖) :
    Tendsto (fun ε => Lk (edge X U ε) X L L) (𝓝[>] 0) (𝓝 (twist X U L + writhe X L)) := by
  have hA := h.tendsto_partA hL hc hε₀ hM0 hM hfar
  have hB := h.tendsto_partB hL hc hε₀ hM0 hM hM' hfar
  have hAB := (hA.add hB).const_mul (1 / (4 * π))
  have e : twist X U L + writhe X L = 1 / (4 * π) *
      ((∫ t in (0 : ℝ)..L, ∫ x in (-(L / 2))..(L / 2), partA X U 0 t x) +
        ∫ t in (0 : ℝ)..L, 2 * triple (deriv X t) (U t) (deriv U t)) := by
    have e1 : ∀ t, ∫ s in (0 : ℝ)..L, gauss X X t s =
        ∫ x in (-(L / 2))..(L / 2), partA X U 0 t x := by
      intro t
      rw [integral_turn (h.gauss_periodic X t) t]
      simp only [gauss_self X U]
    rw [twist, writhe, Lk]
    simp only [e1, intervalIntegral.integral_const_mul]
    field_simp
    ring
  rw [e]
  refine hAB.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have h0 := h.disjoint hL hc hfar hε.1 hε.2
  have cA := h.continuous_partA h0
  have cB := h.continuous_partB h0
  have e2 : ∀ t, ∫ s in (0 : ℝ)..L, gauss (edge X U ε) X t s =
      (∫ x in (-(L / 2))..(L / 2), partA X U ε t x) +
        ∫ x in (-(L / 2))..(L / 2), partB X U ε t x := by
    intro t
    rw [integral_turn (h.gauss_periodic (edge X U ε) t) t]
    simp only [h.gauss_split]
    exact intervalIntegral.integral_add
      ((cA.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).intervalIntegrable _ _)
      ((cB.comp (by fun_prop : Continuous fun x : ℝ => (t, x))).intervalIntegrable _ _)
  rw [Lk]
  simp only [e2]
  rw [intervalIntegral.integral_add]
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cA
      _ _).intervalIntegrable _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cB
      _ _).intervalIntegrable _ _

theorem Closed.continuous_width (h : Closed X U L) {ε₀ : ℝ}
    (hdis : ∀ ε ∈ Ioc 0 ε₀, ∀ s t, edge X U ε t ≠ X s) :
    Continuous fun ε : Ioc (0 : ℝ) ε₀ => Lk (edge X U ε) X L L := by
  have hX1 : ContDiff ℝ 1 X := h.axis.of_le one_le_two
  have hd : ∀ ε t, deriv (edge X U ε) t = deriv X t + ε • deriv U t := fun ε t =>
    (h.hasDerivAt_edge ε t).deriv
  have cX := hX1.continuous
  have cX' := hX1.continuous_deriv le_rfl
  have cU := h.field.continuous
  have cU' := h.field.continuous_deriv le_rfl
  have v : Continuous fun z : Ioc (0 : ℝ) ε₀ × ℝ => (z.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have a1 : Continuous fun z : Ioc (0 : ℝ) ε₀ × ℝ => edge X U z.1 z.2 :=
    (cX.comp continuous_snd).add (v.smul (cU.comp continuous_snd))
  have a2 : Continuous fun z : Ioc (0 : ℝ) ε₀ × ℝ => deriv (edge X U z.1) z.2 := by
    simp only [hd]
    exact (cX'.comp continuous_snd).add (v.smul (cU'.comp continuous_snd))
  exact continuous_Lk (c₁ := fun ε : Ioc (0 : ℝ) ε₀ => edge X U ε) (c₂ := fun _ => X)
    a1 a2 (cX.comp continuous_snd) (cX'.comp continuous_snd)
    (fun ε s t => hdis ε ε.2 t s) L L

/-- **The theorem of Călugăreanu, White and Fuller.** Let `(X, U)` be a closed ribbon whose axis
does not cross itself. For every small width `ε` the other edge `X + ε U` does not meet the axis,
and the linking number of the two is the twist plus the writhe; so `Tw + Wr` is a whole number. -/
theorem calugareanu (h : Closed X U L) (hL : 0 < L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ s t, X s ≠ edge X U ε t) ∧ Lk X (edge X U ε) L L = twist X U L + writhe X L ∧
      ∃ m : ℤ, Lk X (edge X U ε) L L = m := by
  obtain ⟨M, hM1, hM, hM'⟩ := h.bounds hL
  obtain ⟨c, hc, ε₀, hε₀, hfar⟩ := h.far hL
  have hdis : ∀ ε ∈ Ioc 0 ε₀, ∀ s t, edge X U ε t ≠ X s := by
    intro ε hε s t he
    have h1 := h.disjoint hL hc hfar hε.1 hε.2 t (s - t)
    apply h1
    rw [add_sub_cancel, ← he, edge]
    abel
  have hX1 : ContDiff ℝ 1 X := h.axis.of_le one_le_two
  have hedge : ∀ ε, ContDiff ℝ 1 (edge X U ε) := fun ε => hX1.add (h.field.const_smul ε)
  have l1 : Loop X L := ⟨hX1, h.axis_closed⟩
  have l2 : ∀ ε, Loop (edge X U ε) L := fun ε =>
    ⟨hedge ε, fun s => by simp only [edge, h.axis_closed, h.field_closed]⟩
  have hint : ∀ ε ∈ Ioc 0 ε₀, ∃ m : ℤ, Lk (edge X U ε) X L L = m := fun ε hε =>
    linking_integer (l2 ε) l1 (fun s t => hdis ε hε t s) hL hL
  -- the value does not depend on the width
  have hcts := h.continuous_width hdis
  have hconst : ∀ ε ∈ Ioc 0 ε₀, ∀ ε' ∈ Ioc 0 ε₀,
      Lk (edge X U ε) X L L = Lk (edge X U ε') X L L := by
    intro ε hε ε' hε'
    have : PreconnectedSpace (Ioc (0 : ℝ) ε₀) := Subtype.preconnectedSpace isPreconnected_Ioc
    have key := const_of_int (f := fun e : Ioc (0 : ℝ) ε₀ => Lk (edge X U e) X L L)
      isPreconnected_univ hcts.continuousOn (fun e _ => hint e e.2)
      (mem_univ (⟨ε, hε⟩ : Ioc (0 : ℝ) ε₀)) (mem_univ (⟨ε', hε'⟩ : Ioc (0 : ℝ) ε₀))
    exact key
  have hlim := h.tendsto_Lk hL hc hε₀ (by linarith) hM hM' hfar
  refine ⟨ε₀, hε₀, fun ε h1 h2 => ?_⟩
  have hsymm : Lk X (edge X U ε) L L = Lk (edge X U ε) X L L :=
    linking_symm (hedge ε) hX1 fun s t => hdis ε ⟨h1, h2⟩ t s
  have hval : Lk (edge X U ε) X L L = twist X U L + writhe X L := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε' hε'
    exact hconst ε ⟨h1, h2⟩ ε' hε'
  refine ⟨fun s t => (hdis ε ⟨h1, h2⟩ s t).symm, hsymm.trans hval, ?_⟩
  rw [hsymm]
  exact hint ε ⟨h1, h2⟩

/-! ## Examples -/

theorem hasDerivAt_coords {f : ℝ → E3} {f' : E3} {s : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun s => f s i) (f' i) s) : HasDerivAt f f' s := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  refine ((h i).hasFDerivAt.hasFDerivWithinAt (s := univ)).congr_fderiv ?_
  ext
  simp

theorem hasDerivAt_coord {f : ℝ → E3} {f' : E3} {s : ℝ} (h : HasDerivAt f f' s) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (f' i) s :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt (x := f s)).comp_hasDerivAt s h

/-- **A plane curve has no writhe.** -/
theorem writhe_planar {X : ℝ → E3} (hX : Differentiable ℝ X) {n : E3} (hn : n ≠ 0) {k : ℝ}
    (h : ∀ s, dot n (X s) = k) (L : ℝ) : writhe X L = 0 := by
  have hd : ∀ s, dot n (deriv X s) = 0 := by
    intro s
    have h1 : HasDerivAt (fun s => dot n (X s)) (dot n (deriv X s)) s := by
      have hc := hasDerivAt_coord (hX s).hasDerivAt
      exact (((hc 0).const_mul (n 0)).add ((hc 1).const_mul (n 1))).add ((hc 2).const_mul (n 2))
    have h2 : HasDerivAt (fun s => dot n (X s)) 0 s := by
      simp only [h]
      exact hasDerivAt_const s k
    exact h1.unique h2
  have key : ∀ a b c : E3, dot n a = 0 → dot n b = 0 → dot n c = 0 → triple a b c = 0 := by
    intro a b c ha hb hc
    have hnn : 0 < dot n n := by
      rw [← norm_sq_eq]
      exact pow_pos (norm_pos_iff.mpr hn) 2
    have e : dot n n * triple a b c = dot n a * triple n b c + dot n b * triple n c a +
        dot n c * triple n a b := by
      simp only [dot, triple]
      ring
    rw [ha, hb, hc] at e
    have : dot n n * triple a b c = 0 := by rw [e]; ring
    exact (mul_eq_zero.mp this).resolve_left hnn.ne'
  have hg : ∀ s t, gauss X X s t = 0 := by
    intro s t
    have e : dot n (X s - X t) = 0 := by
      have h1 := h s
      have h2 := h t
      simp only [dot, PiLp.sub_apply] at *
      linear_combination h1 - h2
    rw [gauss, key _ _ _ e (hd s) (hd t), zero_div]
  simp [writhe, Lk, hg]

/-- The writhe does not depend on the scale. -/
theorem writhe_scale (X : ℝ → E3) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    writhe (fun s => r • X s) L = writhe X L := by
  have e : ∀ s t, gauss (fun s => r • X s) (fun s => r • X s) s t = gauss X X s t := by
    intro s t
    have hd : ∀ s, deriv (fun s => r • X s) s = r • deriv X s := fun s =>
      deriv_const_smul_field r X
    simp only [gauss, hd]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    have e2 : triple (r • (X s - X t)) (r • deriv X s) (r • deriv X t) =
        r ^ 3 * triple (X s - X t) (deriv X s) (deriv X t) := by
      simp only [triple, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e2, mul_pow, mul_div_mul_left _ _ (pow_pos hr 3).ne']
  simp only [writhe, Lk, e]

/-- The mirror in the plane `x₂ = 0` (the third coordinate changes its sign). -/
noncomputable def mirror (x : E3) : E3 := !₂[x 0, x 1, -x 2]

/-- **A mirror changes the sign of the linking number**, and with it of the writhe. -/
theorem linking_mirror {γ₁ γ₂ : ℝ → E3} (h₁ : Differentiable ℝ γ₁) (h₂ : Differentiable ℝ γ₂)
    (p q : ℝ) : Lk (fun s => mirror (γ₁ s)) (fun t => mirror (γ₂ t)) p q = -Lk γ₁ γ₂ p q := by
  have hd : ∀ {γ : ℝ → E3}, Differentiable ℝ γ → ∀ s,
      deriv (fun s => mirror (γ s)) s = mirror (deriv γ s) := by
    intro γ hγ s
    refine HasDerivAt.deriv ?_
    have hc := hasDerivAt_coord (hγ s).hasDerivAt
    refine hasDerivAt_coords fun i => ?_
    fin_cases i
    · simpa [mirror] using hc 0
    · simpa [mirror] using hc 1
    · simpa [mirror] using (hc 2).fun_neg
  have hn : ∀ x y : E3, ‖mirror x - mirror y‖ = ‖x - y‖ := by
    intro x y
    have : ‖mirror x - mirror y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp [dot, mirror]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have e : ∀ s t, gauss (fun s => mirror (γ₁ s)) (fun t => mirror (γ₂ t)) s t =
      -gauss γ₁ γ₂ s t := by
    intro s t
    simp only [gauss, hd h₁, hd h₂, hn]
    rw [← neg_div]
    congr 1
    simp [triple, mirror]
    ring
  simp only [Lk, e, intervalIntegral.integral_neg]
  ring

/-- **The Frenet ribbon.** If the field is the principal normal, the twist is the total torsion
divided by `2π`: with `N' = -κ T + τ B`, `B = T × N`, the density of the twist is `τ`. -/
theorem twist_frenet {X N B : ℝ → E3} {κ τ : ℝ → ℝ} {L : ℝ}
    (hN : ∀ s, deriv N s = -κ s • deriv X s + τ s • B s)
    (hB : ∀ s, triple (deriv X s) (N s) (B s) = 1) :
    twist X N L = 1 / (2 * π) * ∫ s in (0 : ℝ)..L, τ s := by
  have e : ∀ s, triple (deriv X s) (N s) (deriv N s) = τ s := by
    intro s
    have h1 := hB s
    rw [hN]
    simp only [triple, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination τ s * h1
  simp only [twist, e]

/-- **The closed rod.** Among all distributions of a given total twist the even one is the
cheapest: `∫ ω² ≥ (∫ ω)²/L`. -/
theorem even_twist {ω : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hω : Continuous ω) :
    (∫ s in (0 : ℝ)..L, ω s) ^ 2 / L ≤ ∫ s in (0 : ℝ)..L, ω s ^ 2 := by
  set m := (∫ s in (0 : ℝ)..L, ω s) / L with hm
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..L, (ω s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _
  have e : ∫ s in (0 : ℝ)..L, (ω s - m) ^ 2 =
      (∫ s in (0 : ℝ)..L, ω s ^ 2) - 2 * m * (∫ s in (0 : ℝ)..L, ω s) + L * m ^ 2 := by
    have e1 : ∀ s, (ω s - m) ^ 2 = (ω s ^ 2 - 2 * m * ω s) + m ^ 2 := fun s => by ring
    simp only [e1]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hi : ∫ s in (0 : ℝ)..L, ω s = m * L := by rw [hm]; field_simp
  rw [e, hi] at h0
  rw [hi]
  have : (m * L) ^ 2 / L = m ^ 2 * L := by field_simp
  rw [this]
  nlinarith

/-- The energy of an evenly twisted closed rod: `ω = 2π Tw/L` and `Tw = Lk - Wr`. -/
theorem rod_energy (C L Lk Wr : ℝ) (hL : L ≠ 0) :
    C / 2 * ∫ _s in (0 : ℝ)..L, (2 * π * (Lk - Wr) / L) ^ 2 =
      2 * π ^ 2 * C / L * (Lk - Wr) ^ 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- **Greenhill's formula.** The deflection `w = y + i z = e^{iMs/2A} sin(ks)` solves the equation
`A w'' - i M w' + P w = 0` of a rod under the moment `M` and the compression `P` exactly when
`k² = M²/4A² + P/A`; it vanishes at the hinges `0` and `L` when `k L = π`. -/
theorem greenhill {A M P k : ℝ} (hA : A ≠ 0) (hk : k ^ 2 = M ^ 2 / (4 * A ^ 2) + P / A) :
    let w : ℝ → ℂ := fun s => Complex.exp (Complex.I * (M * s / (2 * A) : ℝ)) * Real.sin (k * s)
    ∃ w' w'' : ℝ → ℂ, (∀ s, HasDerivAt w (w' s) s) ∧ (∀ s, HasDerivAt w' (w'' s) s) ∧
      (∀ s, A * w'' s - Complex.I * M * w' s + P * w s = 0) ∧ w 0 = 0 ∧
      ∀ L, k * L = π → w L = 0 := by
  intro w
  let E : ℝ → ℂ := fun s => Complex.exp (Complex.I * (M * s / (2 * A) : ℝ))
  have hE : ∀ s, HasDerivAt E (Complex.I * (M / (2 * A) : ℝ) * E s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => M * s / (2 * A)) (M / (2 * A)) s := by
      have := ((hasDerivAt_id s).const_mul M).div_const (2 * A)
      simpa using this
    have h2 := (h1.ofReal_comp.const_mul Complex.I).cexp
    refine h2.congr_deriv ?_
    simp only [E]
    ring
  have hS : ∀ s, HasDerivAt (fun s : ℝ => ((Real.sin (k * s) : ℝ) : ℂ))
      ((k * Real.cos (k * s) : ℝ) : ℂ) s := by
    intro s
    have h1 := ((hasDerivAt_id s).const_mul k).sin
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (k * s)) (k * Real.cos (k * s)) s := by
      refine h1.congr_deriv ?_
      simp only [id]
      ring
    exact h2.ofReal_comp
  have hC : ∀ s, HasDerivAt (fun s : ℝ => ((k * Real.cos (k * s) : ℝ) : ℂ))
      ((-(k ^ 2 * Real.sin (k * s)) : ℝ) : ℂ) s := by
    intro s
    have h1 := (((hasDerivAt_id s).const_mul k).cos).const_mul k
    have h2 : HasDerivAt (fun s : ℝ => k * Real.cos (k * s)) (-(k ^ 2 * Real.sin (k * s))) s := by
      refine h1.congr_deriv ?_
      simp only [id]
      ring
    exact h2.ofReal_comp
  refine ⟨fun s => Complex.I * (M / (2 * A) : ℝ) * E s * Real.sin (k * s) +
      E s * (k * Real.cos (k * s) : ℝ),
    fun s => (Complex.I * (M / (2 * A) : ℝ) * (Complex.I * (M / (2 * A) : ℝ) * E s) *
        Real.sin (k * s) + Complex.I * (M / (2 * A) : ℝ) * E s * (k * Real.cos (k * s) : ℝ)) +
      (Complex.I * (M / (2 * A) : ℝ) * E s * (k * Real.cos (k * s) : ℝ) +
        E s * (-(k ^ 2 * Real.sin (k * s)) : ℝ)), fun s => (hE s).mul (hS s),
    fun s => ?_, fun s => ?_, ?_, fun L hL => ?_⟩
  · exact (((hE s).const_mul _).mul (hS s)).add ((hE s).mul (hC s))
  · have hk' : (k : ℂ) ^ 2 = M ^ 2 / (4 * A ^ 2) + P / A := by exact_mod_cast hk
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
    simp only [w]
    change _ + _ * (E s * _) = _
    generalize E s = e
    push_cast
    rw [hk']
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp [w]
  · simp only [w, hL, Real.sin_pi, Complex.ofReal_zero, mul_zero]

/-- The numbers of the text: a plasmid of 5250 base pairs, and the turns before buckling. -/
theorem dna_numbers : (5250 : ℝ) / 10.5 = 500 ∧ (-0.06 : ℝ) * 500 = -30 ∧
    (500 : ℝ) + -30 = 470 ∧ (11.16 : ℝ) < 5250 / 470 ∧ (5250 : ℝ) / 470 < 11.18 ∧
    (438000 : ℝ) < 4.6e6 / 10.5 ∧ (4.6e6 : ℝ) / 10.5 < 438100 ∧
    (1 : ℝ) / (1 / (1 + 0.5)) = 1.5 ∧ (1 : ℝ) / (1 / (1 + 0.3)) = 1.3 ∧
    (1 / 2 : ℝ) * (1 + 1 - 1 + 1 + 1 - 1) = 1 := by
  norm_num

/-- **A closed curve on a sphere has no writhe**, like the seam of a tennis ball. The field that
points out of the sphere has no twist, and the outer edge can be blown up until nothing is
linked. -/
theorem writhe_sphere {X : ℝ → E3} {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h2 : ContDiff ℝ 2 X)
    (harc : ∀ s, ‖deriv X s‖ = 1) (hcl : ∀ s, X (s + L) = X s)
    (hsi : ∀ s t, X s = X t → ∃ k : ℤ, t = s + k * L) (hs : ∀ s, ‖X s‖ = R) :
    writhe X L = 0 := by
  have h1 : ContDiff ℝ 1 X := h2.of_le one_le_two
  have hd : ∀ s, HasDerivAt X (deriv X s) s := fun s =>
    ((h1.differentiable one_ne_zero) s).hasDerivAt
  have hdr : ∀ (r : ℝ) s, deriv (fun s => r • X s) s = r • deriv X s := fun r s =>
    deriv_const_smul_field r X
  have hperp : ∀ s, inner ℝ (deriv X s) (X s) = 0 := by
    intro s
    have e1 := (hd s).norm_sq
    have e2 : HasDerivAt (fun s => ‖X s‖ ^ 2) 0 s := by
      simp only [hs]
      exact hasDerivAt_const s _
    have e3 := e1.unique e2
    rw [real_inner_comm]
    linarith
  have hC : Closed X (fun s => R⁻¹ • X s) L := by
    refine ⟨h2, h1.const_smul R⁻¹, harc, fun s => ?_, fun s => ?_, hcl, fun s => ?_, hsi⟩
    · rw [norm_smul, hs, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne']
    · rw [inner_smul_right, hperp, mul_zero]
    · simp only [hcl]
  have htw : twist X (fun s => R⁻¹ • X s) L = 0 := by
    have e : ∀ s, triple (deriv X s) (R⁻¹ • X s) (deriv (fun s => R⁻¹ • X s) s) = 0 := by
      intro s
      rw [hdr]
      simp only [triple, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [twist, e]
    simp
  obtain ⟨ε₀, hε₀, hmain⟩ := calugareanu hC hL
  obtain ⟨-, hLk, -⟩ := hmain ε₀ hε₀ le_rfl
  rw [htw, zero_add] at hLk
  -- the other edge is the axis blown up by the factor `1 + ε₀/R`
  have he : edge X (fun s => R⁻¹ • X s) ε₀ = fun s => (1 + ε₀ * R⁻¹) • X s := by
    funext s
    simp only [edge, smul_smul, add_smul, one_smul]
  rw [he] at hLk
  rw [← hLk]
  have hfar : ∀ r : ℝ, 1 < r → ∀ s t, (r - 1) * R ≤ ‖X s - r • X t‖ := by
    intro r hr s t
    have e1 : ‖r • X t‖ = r * R := by rw [norm_smul, hs, Real.norm_of_nonneg (by linarith)]
    have e2 := norm_sub_norm_le (r • X t) (X s)
    rw [e1, hs, norm_sub_rev] at e2
    linarith
  have hne : ∀ r : ℝ, 1 < r → ∀ s t, X s ≠ r • X t := by
    intro r hr s t h0
    have := hfar r hr s t
    rw [h0, sub_self, norm_zero] at this
    nlinarith [mul_pos (sub_pos.mpr hr) hR]
  have l1 : Loop X L := ⟨h1, hcl⟩
  have l2 : ∀ r : ℝ, Loop (fun s => r • X s) L := fun r =>
    ⟨h1.const_smul r, fun s => by simp only [hcl]⟩
  set a := 1 + ε₀ * R⁻¹ with ha
  have ha1 : 1 < a := by
    have : 0 < ε₀ * R⁻¹ := by positivity
    linarith
  set K := L * L / (4 * π * R ^ 2) with hK
  have hK0 : 0 < K := by positivity
  set b := 2 + 4 * K with hb
  have hb1 : 1 < b := by linarith
  have hdef : Lk X (fun s => a • X s) L L = Lk X (fun s => b • X s) L L := by
    have cX := h1.continuous
    have cX' := h1.continuous_deriv le_rfl
    have v : Continuous fun z : ℝ × ℝ => (1 - z.1) * a + z.1 * b := by fun_prop
    have key := linking_deform (c₁ := fun _ => X)
      (c₂ := fun u s => ((1 - u) * a + u * b) • X s) hL hL (cX.comp continuous_snd)
      (cX'.comp continuous_snd) (v.smul (cX.comp continuous_snd))
      (by
        simp only [hdr]
        exact v.smul (cX'.comp continuous_snd)) (fun _ => l1) (fun u => l2 _)
      (fun u hu s t => hne _ (by
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0]
          linarith
        · nlinarith [mul_pos h0 (sub_pos.mpr hb1),
            mul_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr ha1).le]) s t)
    simpa using key
  rw [hdef]
  obtain ⟨m, hm⟩ := linking_integer l1 (l2 b) (hne b hb1) hL hL
  have hbound : |Lk X (fun s => b • X s) L L| < 1 := by
    have g : ∀ s t, ‖gauss X (fun s => b • X s) s t‖ ≤ b / ((b - 1) * R) ^ 2 := by
      intro s t
      have e1 := hfar b hb1 s t
      have e0 : 0 < (b - 1) * R := mul_pos (by linarith) hR
      have e2 : 0 < ‖X s - b • X t‖ := e0.trans_le e1
      rw [gauss, hdr, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos e2 3)]
      have e3 : |triple (X s - b • X t) (deriv X s) (b • deriv X t)| ≤ ‖X s - b • X t‖ * b := by
        refine (triple_abs_le _ _ _).trans (le_of_eq ?_)
        rw [harc, norm_smul, harc, Real.norm_of_nonneg (by linarith)]
        ring
      calc _ ≤ ‖X s - b • X t‖ * b / ‖X s - b • X t‖ ^ 3 :=
            div_le_div_of_nonneg_right e3 (by positivity)
        _ = b / ‖X s - b • X t‖ ^ 2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (pow_pos e0 2)
            (pow_le_pow_left₀ e0.le e1 2)
    have i1 : ∀ s, ‖∫ t in (0 : ℝ)..L, gauss X (fun s => b • X s) s t‖ ≤
        b / ((b - 1) * R) ^ 2 * |L - 0| := fun s =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => g s t
    have i2 : ‖∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..L, gauss X (fun s => b • X s) s t‖ ≤
        b / ((b - 1) * R) ^ 2 * |L - 0| * |L - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => i1 s
    rw [Lk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
    rw [sub_zero, abs_of_pos hL, Real.norm_eq_abs] at i2
    have e4 : 1 / (4 * π) * (b / ((b - 1) * R) ^ 2 * L * L) = K * b / (b - 1) ^ 2 := by
      have : b - 1 ≠ 0 := by linarith
      rw [hK]
      field_simp
    have e5 : K * b / (b - 1) ^ 2 < 1 := by
      rw [div_lt_one (by have : 0 < b - 1 := by linarith
                         positivity)]
      rw [hb]
      nlinarith [hK0, mul_pos hK0 hK0]
    calc _ ≤ 1 / (4 * π) * (b / ((b - 1) * R) ^ 2 * L * L) :=
          mul_le_mul_of_nonneg_left i2 (by positivity)
      _ < 1 := by rw [e4]; exact e5
  rw [hm] at hbound ⊢
  have : |m| < 1 := by exact_mod_cast hbound
  rw [Int.abs_lt_one_iff.mp this]
  simp

/-- The unit circle. -/
noncomputable def ring (s : ℝ) : E3 := !₂[Real.cos s, Real.sin s, 0]

/-- A field along the circle that turns `n` times about it. -/
noncomputable def turning (n : ℤ) (s : ℝ) : E3 :=
  !₂[Real.sin (n * s) * Real.cos s, Real.sin (n * s) * Real.sin s, Real.cos (n * s)]

theorem hasDerivAt_ring (s : ℝ) :
    HasDerivAt ring !₂[-Real.sin s, Real.cos s, 0] s := by
  refine hasDerivAt_coords fun i => ?_
  fin_cases i
  · simpa [ring] using Real.hasDerivAt_cos s
  · simpa [ring] using Real.hasDerivAt_sin s
  · simpa [ring] using hasDerivAt_const s (0 : ℝ)

theorem hasDerivAt_turning (n : ℤ) (s : ℝ) :
    HasDerivAt (turning n) !₂[n * Real.cos (n * s) * Real.cos s - Real.sin (n * s) * Real.sin s,
      n * Real.cos (n * s) * Real.sin s + Real.sin (n * s) * Real.cos s,
      -(n * Real.sin (n * s))] s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (n * s)) (n * Real.cos (n * s)) s := by
    refine (((hasDerivAt_id s).const_mul (n : ℝ)).sin).congr_deriv ?_
    simp only [id]
    ring_nf
  have h2 : HasDerivAt (fun s : ℝ => Real.cos (n * s)) (-(n * Real.sin (n * s))) s := by
    refine (((hasDerivAt_id s).const_mul (n : ℝ)).cos).congr_deriv ?_
    simp only [id]
    ring_nf
  refine hasDerivAt_coords fun i => ?_
  fin_cases i
  · refine HasDerivAt.congr_deriv (f' := n * Real.cos (n * s) * Real.cos s +
      Real.sin (n * s) * -Real.sin s) ?_ (by simp; ring_nf)
    simpa [turning] using h1.fun_mul (Real.hasDerivAt_cos s)
  · simpa [turning] using h1.fun_mul (Real.hasDerivAt_sin s)
  · simpa [turning] using h2

theorem contDiff_coords {f : ℝ → E3} {n : WithTop ℕ∞}
    (h : ∀ i : Fin 3, ContDiff ℝ n fun s => f s i) : ContDiff ℝ n f :=
  contDiff_euclidean.mpr h

/-- The circle with a field that turns `n` times is a closed ribbon. -/
theorem closed_ring (n : ℤ) : Closed ring (turning n) (2 * π) := by
  have hd : ∀ s, deriv ring s = !₂[-Real.sin s, Real.cos s, 0] := fun s =>
    (hasDerivAt_ring s).deriv
  have unitn : ∀ x : E3, dot x x = 1 → ‖x‖ = 1 := by
    intro x hx
    rw [← norm_sq_eq] at hx
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hx
  refine ⟨?_, ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · refine contDiff_coords fun i => ?_
    fin_cases i
    · simpa [ring] using Real.contDiff_cos
    · simpa [ring] using Real.contDiff_sin
    · simpa [ring] using contDiff_const
  · refine contDiff_coords fun i => ?_
    have c1 : ContDiff ℝ 1 fun s : ℝ => Real.sin (n * s) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have c2 : ContDiff ℝ 1 fun s : ℝ => Real.cos (n * s) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    fin_cases i
    · simpa [turning] using c1.mul Real.contDiff_cos
    · simpa [turning] using c1.mul Real.contDiff_sin
    · simpa [turning] using c2
  · apply unitn
    rw [hd]
    simp [dot]
    nlinarith [Real.sin_sq_add_cos_sq s]
  · apply unitn
    simp only [dot, turning]
    simp
    linear_combination Real.sin (n * s) ^ 2 * Real.sin_sq_add_cos_sq s +
      Real.sin_sq_add_cos_sq (n * s)
  · rw [hd]
    simp [turning, Fin.sum_univ_three, PiLp.inner_apply]
    ring_nf
  · simp [ring]
  · have e : (n : ℝ) * (s + 2 * π) = n * s + n * (2 * π) := by ring_nf
    simp [turning, e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · intro s t h
    have h0 := congrArg (fun x : E3 => x 0) h
    have h1 := congrArg (fun x : E3 => x 1) h
    simp only [ring, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have := Real.Angle.cos_sin_inj h0.symm h1.symm
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp this
    exact ⟨k, by linarith⟩

/-- **The ring with `n` turns.** Its twist is `n` and its writhe is `0`, so its two edges are linked
`n` times; for `n = ±1` they form a Hopf link. -/
theorem twisted_ring (n : ℤ) :
    twist ring (turning n) (2 * π) = n ∧ writhe ring (2 * π) = 0 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Lk ring (edge ring (turning n) ε) (2 * π) (2 * π) = n := by
  have htw : twist ring (turning n) (2 * π) = n := by
    have e : ∀ s, triple (deriv ring s) (turning n s) (deriv (turning n) s) = n := by
      intro s
      rw [(hasDerivAt_ring s).deriv, (hasDerivAt_turning n s).deriv]
      simp only [triple, turning]
      simp
      have h1 := Real.sin_sq_add_cos_sq s
      have h2 := Real.sin_sq_add_cos_sq (n * s)
      linear_combination (n * (Real.sin (n * s) ^ 2 + Real.cos (n * s) ^ 2)) * h1 + n * h2
    simp only [twist, e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  have hwr : writhe ring (2 * π) = 0 := by
    refine writhe_planar (n := !₂[0, 0, 1]) (k := 0)
      (fun s => (hasDerivAt_ring s).differentiableAt) ?_ (fun s => ?_) _
    · intro h
      have := congrArg (fun x : E3 => x 2) h
      simp at this
    · simp [dot, ring]
  obtain ⟨ε₀, hε₀, h⟩ := calugareanu (closed_ring n) (by positivity)
  refine ⟨htw, hwr, ε₀, hε₀, fun ε h1 h2 => ?_⟩
  rw [(h ε h1 h2).2.1, htw, hwr, add_zero]

end Ribbon
