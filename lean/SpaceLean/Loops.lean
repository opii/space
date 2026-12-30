import Mathlib
import SpaceLean.IntroStokes
import SpaceLean.Riemann
import SpaceLean.SurfaceMetric

/-!
# What a closed loop measures

Curvature is what a vector remembers of a loop, torsion is the step by which the loop fails to
close. Both sentences are proved here from the definitions, for small loops in every dimension and
for the boundary of a whole region.

* **Short flows** (`flow_taylor`, `gap`): the solution of `x' = F(x)` to the third order, uniformly
  in the starting point, and the gap `ε² [X, Y] + O(ε³)` of four short flows.
* **Curvature** (`small_loop`): for a connection `d + A` of class `C²` on a bundle with any normed
  fibre, the parallel transport around the parallelogram with the sides `εu`, `εv` is
  `1 - ε² F(u, v) + O(ε³)`, where `F = dA + A ∧ A`. The transports exist (`transport_exists`).
* **Torsion** (`torsion_loop`): the parallelogram of autoparallels, each side carried along the
  other, fails to close by `ε² T(u, v) + O(ε³)`.
* **Stokes' formula for 1-forms** on a surface glued from finitely many patches, in any normed
  space (`form_stokes`); the gluing is that of `IntroStokes.lean`.
* **A complex line** (`line_holonomy`): with `A = -iα` the transport around the boundary is
  `exp (i ∮ α) = exp (i ∬ dα)`: the phase of a charge around a flux.
* **A surface** (`rim_holonomy`): a tangent vector carried parallel around the boundary of a region
  `D` turns by `∬_D K dA`, for every metric of class `C²` and every region cut into patches.
* **Crystals** (`burgers`): if the connection is flat, with a parallel coframe `θ`, then
  `dθ = θ(T)` (`first_structure`) and the Burgers vector `∮ θ` is the torsion inside.
-/

set_option maxSynthPendingDepth 3

namespace Loops

/-! ## Short flows, small loops -/

section Small
open Set Filter Topology Asymptotics Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map of class `C²` differs from its linear part by a square, uniformly near a point. -/
theorem quadratic_bound {F : E → E} {z : E} (hF : ContDiffAt ℝ 2 F z) :
    ∃ K, 0 ≤ K ∧ ∃ R > 0, (∀ y ∈ ball z R, ‖F y‖ ≤ K ∧ ‖fderiv ℝ F y‖ ≤ K) ∧
      (∀ y ∈ ball z R, ∀ w ∈ ball z R, ‖F w - F y‖ ≤ K * ‖w - y‖) ∧
      ∀ y ∈ ball z R, ∀ w ∈ ball z R, ‖F w - F y - fderiv ℝ F y (w - y)‖ ≤ K * ‖w - y‖ ^ 2 := by
  obtain ⟨K₀, t₀, ht₀, h₀⟩ := (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨K₁, t₁, ht₁, h₁⟩ :=
    (hF.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨R, hR, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht₀ ht₁) hd)
  have hz : z ∈ ball z R := mem_ball_self hR
  have lip : ∀ y ∈ ball z R, ∀ w ∈ ball z R, ‖F w - F y‖ ≤ K₀ * ‖w - y‖ := fun y hy w hw =>
    h₀.norm_sub_le (hB hw).1.1 (hB hy).1.1
  have der : ∀ y ∈ ball z R, ‖fderiv ℝ F y‖ ≤ K₀ := fun y hy =>
    norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy) (h₀.mono fun q hq => (hB hq).1.1)
  refine ⟨K₀ + K₁ + ‖F z‖ + K₀ * R, by positivity, R, hR, fun y hy => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := lip z hz y hy
    have h2 : ‖y - z‖ ≤ R := (mem_ball_iff_norm.1 hy).le
    have h3 : ‖F y‖ ≤ ‖F z‖ + ‖F y - F z‖ := by
      simpa using norm_add_le (F z) (F y - F z)
    have h4 : (K₀ : ℝ) * ‖y - z‖ ≤ K₀ * R := by gcongr
    have := K₀.2; have := K₁.2
    linarith [(K₀.2 : (0 : ℝ) ≤ K₀), (K₁.2 : (0 : ℝ) ≤ K₁)]
  · have := der y hy
    have h4 : (0 : ℝ) ≤ K₀ * R := by positivity
    linarith [(K₁.2 : (0 : ℝ) ≤ K₁), norm_nonneg (F z)]
  · intro y hy w hw
    refine (lip y hy w hw).trans ?_
    have h4 : (0 : ℝ) ≤ K₀ * R := by positivity
    gcongr
    linarith [(K₁.2 : (0 : ℝ) ≤ K₁), norm_nonneg (F z)]
  · intro y hy w hw
    have hc : Convex ℝ (ball z R ∩ closedBall y ‖w - y‖) :=
      (convex_ball z R).inter (convex_closedBall y _)
    have m1 : y ∈ ball z R ∩ closedBall y ‖w - y‖ := ⟨hy, mem_closedBall_self (norm_nonneg _)⟩
    have m2 : w ∈ ball z R ∩ closedBall y ‖w - y‖ := ⟨hw, mem_closedBall_iff_norm.2 le_rfl⟩
    have d1 : ∀ q ∈ ball z R ∩ closedBall y ‖w - y‖,
        HasFDerivWithinAt F (fderiv ℝ F q) (ball z R ∩ closedBall y ‖w - y‖) q := fun q hq =>
      DifferentiableAt.hasFDerivAt (hB hq.1).2 |>.hasFDerivWithinAt
    have d2 : ∀ q ∈ ball z R ∩ closedBall y ‖w - y‖,
        ‖fderiv ℝ F q - fderiv ℝ F y‖ ≤ K₁ * ‖w - y‖ := fun q hq => by
      refine (h₁.norm_sub_le (hB hq.1).1.2 (hB hy).1.2).trans ?_
      gcongr
      exact mem_closedBall_iff_norm.1 hq.2
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' d1 d2 hc m1 m2
    refine h.trans ?_
    have h4 : (0 : ℝ) ≤ K₀ * R := by positivity
    have h5 : (K₁ : ℝ) ≤ K₀ + K₁ + ‖F z‖ + K₀ * R := by
      linarith [(K₀.2 : (0 : ℝ) ≤ K₀), norm_nonneg (F z)]
    calc (K₁ : ℝ) * ‖w - y‖ * ‖w - y‖ = K₁ * ‖w - y‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- **The third order of a short flow**, uniformly in the starting point: a solution of `x' = F(x)`
that starts at `y` near `z` is at the time `ε` at `y + ε F(y) + ε²/2 DF(y) F(y) + O(ε³)`. -/
theorem flow_taylor {F : E → E} {z : E} (hF : ContDiffAt ℝ 2 F z) :
    ∃ C, 0 ≤ C ∧ ∃ δ > 0, ∀ y ∈ ball z δ, ∀ ε ∈ Ioc 0 δ, ∀ γ : ℝ → E, γ 0 = y →
      (∀ s ∈ Icc 0 ε, HasDerivWithinAt γ (F (γ s)) (Icc 0 ε) s) →
      ‖γ ε - (y + ε • F y + (ε ^ 2 / 2) • fderiv ℝ F y (F y))‖ ≤ C * ε ^ 3 := by
  obtain ⟨K, hK, R, hR, b0, b1, b2⟩ := quadratic_bound hF
  set c := K + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨K * c ^ 2 + K * (K * c), by positivity, min (R / 2) (R / (2 * (c + 1))),
    by positivity, fun y hy ε hε γ h0 hγ => ?_⟩
  have hy' : ‖y - z‖ < R / 2 := (mem_ball_iff_norm.1 hy).trans_le (min_le_left _ _)
  have hε1 : c * ε < R / 2 := by
    have h1 : ε ≤ R / (2 * (c + 1)) := hε.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hε.1]
  have near : ∀ s ∈ Icc 0 ε, ∀ q, ‖q - y‖ ≤ c * s → q ∈ ball z R := by
    intro s hs q hq
    rw [mem_ball_iff_norm]
    have h1 : c * s ≤ c * ε := by gcongr; exact hs.2
    calc ‖q - z‖ = ‖(q - y) + (y - z)‖ := by congr 1; abel
      _ ≤ ‖q - y‖ + ‖y - z‖ := norm_add_le _ _
      _ < R := by linarith
  have hyR : y ∈ ball z R := near 0 ⟨le_rfl, hε.1.le⟩ y (by simp)
  have hcont : ContinuousOn γ (Icc 0 ε) := fun s hs => (hγ s hs).continuousWithinAt
  -- the solution does not run away
  have s1 : ∀ s ∈ Icc 0 ε, ‖γ s - y‖ ≤ c * s := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := fun s => γ s - y)
      (f' := fun s => F (γ s)) (B := fun s => c * s) (B' := fun _ => c)
      (hcont.sub continuousOn_const) (fun s hs => ?_) (by simp [h0]) (by fun_prop)
      (fun s _ => by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt)
      (fun s hs h => ?_)
    · exact ((hγ s ⟨hs.1, hs.2.le⟩).sub_const y).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    · have := (b0 _ (near s ⟨hs.1, hs.2.le⟩ (γ s) h.le)).1
      linarith
  have mem : ∀ s ∈ Icc 0 ε, γ s ∈ ball z R := fun s hs => near s hs _ (s1 s hs)
  have sub : ∀ s ∈ Icc 0 ε, ∀ q ∈ Icc 0 s, q ∈ Icc 0 ε := fun s hs q hq => ⟨hq.1, hq.2.trans hs.2⟩
  have dl : ∀ (v : E) (q : ℝ) (S : Set ℝ), HasDerivWithinAt (fun s : ℝ => s • v) v S q :=
    fun v q S => by simpa using ((hasDerivAt_id q).smul_const v).hasDerivWithinAt
  have s2 : ∀ s ∈ Icc 0 ε, ‖γ s - y - s • F y‖ ≤ K * c * s ^ 2 := by
    intro s hs
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun q => γ q - y - q • F y)
      (f' := fun q => F (γ q) - F y) (a := 0) (b := s) (C := K * (c * s))
      (fun q hq => (((hγ q (sub s hs q hq)).mono (Icc_subset_Icc_right hs.2)).sub_const y).sub
        (dl _ _ _))
      (fun q hq => (b1 y hyR _ (mem q (sub s hs q ⟨hq.1, hq.2.le⟩))).trans (by
        have h1 := s1 q (sub s hs q ⟨hq.1, hq.2.le⟩)
        have h2 : c * q ≤ c * s := by gcongr; exact hq.2.le
        gcongr; exact h1.trans h2)) s ⟨hs.1, le_rfl⟩
    simp only [h0, sub_self, zero_smul, sub_zero] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun q => γ q - y - q • F y - (q ^ 2 / 2) • fderiv ℝ F y (F y))
    (f' := fun q => F (γ q) - F y - q • fderiv ℝ F y (F y)) (a := 0) (b := ε)
    (C := (K * c ^ 2 + K * (K * c)) * ε ^ 2)
    (fun q hq => (((hγ q hq).sub_const y).sub (dl _ _ _)).sub (by
      have h1 : HasDerivAt (fun q : ℝ => q ^ 2 / 2) q q := by
        simpa using ((hasDerivAt_pow 2 q).div_const 2)
      exact (h1.smul_const _).hasDerivWithinAt))
    (fun q hq => by
      have hq' : q ∈ Icc 0 ε := ⟨hq.1, hq.2.le⟩
      have e : F (γ q) - F y - q • fderiv ℝ F y (F y) =
          (F (γ q) - F y - fderiv ℝ F y (γ q - y)) + fderiv ℝ F y (γ q - y - q • F y) := by
        simp only [map_sub, map_smul]; abel
      rw [e]
      have t1 : ‖F (γ q) - F y - fderiv ℝ F y (γ q - y)‖ ≤ K * (c * q) ^ 2 :=
        (b2 y hyR _ (mem q hq')).trans (by gcongr; exact s1 q hq')
      have t2 : ‖fderiv ℝ F y (γ q - y - q • F y)‖ ≤ K * (K * c * q ^ 2) :=
        ((fderiv ℝ F y).le_opNorm _).trans
          (mul_le_mul (b0 y hyR).2 (s2 q hq') (norm_nonneg _) hK)
      have t3 : q ^ 2 ≤ ε ^ 2 := by gcongr; exacts [hq.1, hq.2.le]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ K * (c * q) ^ 2 + K * (K * c * q ^ 2) := add_le_add t1 t2
        _ = (K * c ^ 2 + K * (K * c)) * q ^ 2 := by ring
        _ ≤ _ := by gcongr) ε ⟨hε.1.le, le_rfl⟩
  have e : γ ε - (y + ε • F y + (ε ^ 2 / 2) • fderiv ℝ F y (F y)) =
      γ ε - y - ε • F y - (ε ^ 2 / 2) • fderiv ℝ F y (F y) := by abel
  rw [e]
  simp only [h0, sub_self, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The path `ζ` leaves `z` with the second order `ζ(ε) = z + ε a + ε² b + O(ε³)`, `ε > 0`. -/
def Jet (ζ : ℝ → E) (z a b : E) : Prop :=
  (fun ε => ζ ε - (z + ε • a + ε ^ 2 • b)) =O[𝓝[>] 0] fun ε : ℝ => ε ^ 3

/-- For every short time `ε` a solution of `x' = F(x)` leads from `ζ(ε)` to `η(ε)` in the time `ε`.
-/
def Run (F : E → E) (ζ η : ℝ → E) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → E, γ 0 = ζ ε ∧ γ ε = η ε ∧
    ∀ s ∈ Icc 0 ε, HasDerivWithinAt γ (F (γ s)) (Icc 0 ε) s

theorem jet_const (z : E) : Jet (fun _ => z) z 0 0 := by
  simp [Jet, isBigO_zero]

theorem Jet.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] E')
    {ζ : ℝ → E} {z a b : E} (h : Jet ζ z a b) : Jet (fun ε => L (ζ ε)) (L z) (L a) (L b) := by
  have e : (fun ε => L (ζ ε) - (L z + ε • L a + ε ^ 2 • L b)) =
      fun ε : ℝ => L (ζ ε - (z + ε • a + ε ^ 2 • b)) := by
    funext ε; simp only [map_sub, map_add, map_smul]
  unfold Jet
  rw [e]
  exact (L.isBigO_comp _ _).trans h

theorem powers {m n : ℕ} (h : m ≤ n) :
    (fun ε : ℝ => ε ^ n) =O[𝓝[>] 0] fun ε : ℝ => ε ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  rw [Real.norm_of_nonneg (by have := hε.1; positivity),
    Real.norm_of_nonneg (by have := hε.1; positivity), one_mul]
  exact pow_le_pow_of_le_one hε.1.le hε.2 h

theorem scaled (n : ℕ) (v : E) : (fun ε : ℝ => ε ^ n • v) =O[𝓝[>] 0] fun ε : ℝ => ε ^ n :=
  IsBigO.of_bound ‖v‖ (Eventually.of_forall fun ε => by rw [norm_smul, mul_comm])

theorem Jet.second {ζ : ℝ → E} {z a b : E} (h : Jet ζ z a b) :
    (fun ε => ζ ε - z - ε • a) =O[𝓝[>] 0] fun ε : ℝ => ε ^ 2 := by
  have e : (fun ε => ζ ε - z - ε • a) =
      fun ε : ℝ => (ζ ε - (z + ε • a + ε ^ 2 • b)) + ε ^ 2 • b := by
    funext ε; module
  rw [e]
  exact (h.trans (powers (by norm_num))).add (scaled 2 b)

theorem Jet.first {ζ : ℝ → E} {z a b : E} (h : Jet ζ z a b) :
    (fun ε => ζ ε - z) =O[𝓝[>] 0] fun ε : ℝ => ε ^ 1 := by
  have e : (fun ε => ζ ε - z) = fun ε : ℝ => (ζ ε - z - ε • a) + ε ^ 1 • a := by
    funext ε; module
  rw [e]
  exact (h.second.trans (powers (by norm_num))).add (scaled 1 a)

theorem Jet.tendsto {ζ : ℝ → E} {z a b : E} (h : Jet ζ z a b) : Tendsto ζ (𝓝[>] 0) (𝓝 z) := by
  have h1 : Tendsto (fun ε : ℝ => ε ^ 1) (𝓝[>] 0) (𝓝 0) := by
    simp only [pow_one]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (h.first.trans_tendsto h1).add_const z

/-- **One short step.** The flow of a field `F` of class `C²` changes the second order `(a, b)` of a
path into `(a + F(z), b + DF(z) a + ½ DF(z) F(z))`. -/
theorem jet_step {F : E → E} {z : E} (hF : ContDiffAt ℝ 2 F z) {ζ η : ℝ → E} {a b : E}
    (h : Jet ζ z a b) (hr : Run F ζ η) :
    Jet η z (a + F z) (b + fderiv ℝ F z a + (1 / 2 : ℝ) • fderiv ℝ F z (F z)) := by
  obtain ⟨C, hC, δ, hδ, hflow⟩ := flow_taylor hF
  obtain ⟨K, hK, R, hR, -, -, b2⟩ := quadratic_bound hF
  have ht := h.tendsto
  have r1 : (fun ε => η ε - (ζ ε + ε • F (ζ ε) + (ε ^ 2 / 2) • fderiv ℝ F (ζ ε) (F (ζ ε))))
      =O[𝓝[>] 0] fun ε : ℝ => ε ^ 3 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hr, ht (ball_mem_nhds z hδ), Ioc_mem_nhdsGT hδ] with ε ⟨γ, h0, h1, h2⟩ hz hε
    rw [← h1, Real.norm_of_nonneg (by have := hε.1; positivity)]
    exact hflow _ hz ε hε γ h0 h2
  have r2 : (fun ε => F (ζ ε) - F z - fderiv ℝ F z (ζ ε - z)) =O[𝓝[>] 0]
      fun ε : ℝ => ε ^ 2 := by
    have h1 : (fun ε => F (ζ ε) - F z - fderiv ℝ F z (ζ ε - z)) =O[𝓝[>] 0]
        fun ε => ‖ζ ε - z‖ ^ 2 := by
      refine IsBigO.of_bound K ?_
      filter_upwards [ht (ball_mem_nhds z hR)] with ε hz
      rw [Real.norm_of_nonneg (by positivity)]
      exact b2 z (mem_ball_self hR) _ hz
    refine h1.trans ?_
    have := (h.first.norm_left).pow 2
    simpa [← pow_mul] using this
  have r3 : (fun ε => fderiv ℝ F z (ζ ε - z) - ε • fderiv ℝ F z a) =O[𝓝[>] 0]
      fun ε : ℝ => ε ^ 2 := by
    have e : (fun ε => fderiv ℝ F z (ζ ε - z) - ε • fderiv ℝ F z a) =
        fun ε : ℝ => fderiv ℝ F z (ζ ε - z - ε • a) := by
      funext ε; simp only [map_sub, map_smul]
    rw [e]
    exact ((fderiv ℝ F z).isBigO_comp _ _).trans h.second
  have r4 : (fun ε : ℝ => ε • (F (ζ ε) - F z - ε • fderiv ℝ F z a)) =O[𝓝[>] 0]
      fun ε : ℝ => ε ^ 3 := by
    have h1 : (fun ε => F (ζ ε) - F z - ε • fderiv ℝ F z a) =O[𝓝[>] 0] fun ε : ℝ => ε ^ 2 := by
      refine (r2.add r3).congr_left fun ε => ?_
      abel
    have h2 := (isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).smul h1
    refine h2.congr_right fun ε => ?_
    rw [smul_eq_mul]; ring
  have hG : DifferentiableAt ℝ (fun y => fderiv ℝ F y (F y)) z :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (hF.differentiableAt (by norm_num))
  have r5 : (fun ε : ℝ => (ε ^ 2 / 2) • (fderiv ℝ F (ζ ε) (F (ζ ε)) - fderiv ℝ F z (F z)))
      =O[𝓝[>] 0] fun ε : ℝ => ε ^ 3 := by
    have h1 := (hG.isBigO_sub.comp_tendsto ht).trans h.first
    have h0 : (fun ε : ℝ => ε ^ 2 / 2) =O[𝓝[>] 0] fun ε : ℝ => ε ^ 2 := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      linarith [sq_nonneg ε]
    have h2 := h0.smul h1
    refine h2.congr_right fun ε => ?_
    rw [smul_eq_mul]; ring
  unfold Jet at h ⊢
  refine (((r1.add h).add r4).add r5).congr_left fun ε => ?_
  module

/-- **The gap of four short flows, to the third order**: along `X`, along `Y`, back along `X`, back
along `Y` leads from `z` to `z + ε² [X, Y](z) + O(ε³)`. -/
theorem gap {X Y : E → E} {z : E} (hX : ContDiffAt ℝ 2 X z) (hY : ContDiffAt ℝ 2 Y z)
    {ζ₁ ζ₂ ζ₃ ζ₄ : ℝ → E} (h₁ : Run X (fun _ => z) ζ₁) (h₂ : Run Y ζ₁ ζ₂)
    (h₃ : Run (fun x => -X x) ζ₂ ζ₃) (h₄ : Run (fun x => -Y x) ζ₃ ζ₄) :
    Jet ζ₄ z 0 (VectorField.lieBracket ℝ X Y z) := by
  have j := jet_step hY.neg (jet_step hX.neg (jet_step hY (jet_step hX (jet_const z) h₁) h₂) h₃) h₄
  have e1 : fderiv ℝ (fun x => -X x) z = -fderiv ℝ X z := fderiv_neg
  have e2 : fderiv ℝ (fun x => -Y x) z = -fderiv ℝ Y z := fderiv_neg
  rw [e1, e2] at j
  convert j using 1
  · simp
  · simp only [VectorField.lieBracket, neg_apply, map_add, map_neg, map_zero]
    module

section Transport
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E → E →L[ℝ] G →L[ℝ] G} {p u v : E}

/-- **The curvature** `F = dA + A ∧ A` of the connection `d + A` on a bundle with the fibre `G`. -/
noncomputable def curvature (A : E → E →L[ℝ] G →L[ℝ] G) (p u v : E) : G →L[ℝ] G :=
  fderiv ℝ A p u v - fderiv ℝ A p v u + (A p u * A p v - A p v * A p u)

/-- `M` is the **parallel transport** along the segment `q + s w`, `0 ≤ s ≤ ε`: every column of it
is a parallel section, `M' = -A(w) M`, and it starts as the identity. -/
structure IsTransport (A : E → E →L[ℝ] G →L[ℝ] G) (q w : E) (ε : ℝ) (M : ℝ → G →L[ℝ] G) :
    Prop where
  start : M 0 = 1
  parallel : ∀ s ∈ Icc 0 ε, HasDerivWithinAt M (-(A (q + s • w) w * M s)) (Icc 0 ε) s

/-- The horizontal field over the constant vector `w`. -/
noncomputable def lift (A : E → E →L[ℝ] G →L[ℝ] G) (w : E) (x : E × (G →L[ℝ] G)) :
    E × (G →L[ℝ] G) := (w, -(A x.1 w * x.2))

theorem lift_smooth (hA : ContDiffAt ℝ 2 A p) (w : E) (M : G →L[ℝ] G) :
    ContDiffAt ℝ 2 (lift A w) (p, M) := by
  have h1 : ContDiffAt ℝ 2 (fun x : E × (G →L[ℝ] G) => A x.1 w) (p, M) :=
    (hA.comp (p, M) contDiffAt_fst).clm_apply contDiffAt_const
  exact contDiffAt_const.prodMk (h1.clm_comp contDiffAt_snd).neg

theorem fderiv_lift (hA : ContDiffAt ℝ 2 A p) (w : E) (M : G →L[ℝ] G) (h : E) (N : G →L[ℝ] G) :
    fderiv ℝ (lift A w) (p, M) (h, N) = (0, -(fderiv ℝ A p h w * M + A p w * N)) := by
  have d : HasFDerivAt A (fderiv ℝ A p) p := (hA.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : HasFDerivAt (fun x : E × (G →L[ℝ] G) => A x.1 w) _ (p, M) :=
    (d.comp (p, M) hasFDerivAt_fst).clm_apply (hasFDerivAt_const w (p, M))
  have h2 : HasFDerivAt (lift A w) _ (p, M) :=
    (hasFDerivAt_const w (p, M)).prodMk (h1.clm_comp hasFDerivAt_snd).neg
  rw [h2.fderiv]
  ext1
  · simp
  · simp only [ContinuousLinearMap.prod_apply, neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero,
      ContinuousLinearMap.mul_def, zero_add]
    rw [add_comm]

/-- A transport carries a frame along the horizontal field. -/
theorem IsTransport.run {q w : E} {ε : ℝ} {M : ℝ → G →L[ℝ] G} (h : IsTransport A q w ε M)
    (N : G →L[ℝ] G) : ∀ s ∈ Icc 0 ε, HasDerivWithinAt (fun s => (q + s • w, M s * N))
      (lift A w (q + s • w, M s * N)) (Icc 0 ε) s := by
  intro s hs
  have h1 : HasDerivWithinAt (fun s : ℝ => q + s • w) w (Icc 0 ε) s := by
    simpa using (((hasDerivAt_id s).smul_const w).const_add q).hasDerivWithinAt
  refine (h1.prodMk ((h.parallel s hs).mul_const N)).congr_deriv ?_
  simp [lift, mul_assoc]

/-- **Curvature is the holonomy of a small loop.** The parallel transport around the parallelogram
`p → p + εu → p + εu + εv → p + εv → p` is `1 - ε² F(u, v) + O(ε³)`. -/
theorem small_loop (hA : ContDiffAt ℝ 2 A p) {M₁ M₂ M₃ M₄ : ℝ → ℝ → G →L[ℝ] G}
    (h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsTransport A p u ε (M₁ ε))
    (h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsTransport A (p + ε • u) v ε (M₂ ε))
    (h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsTransport A (p + ε • u + ε • v) (-u) ε (M₃ ε))
    (h₄ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsTransport A (p + ε • v) (-v) ε (M₄ ε)) :
    (fun ε => M₄ ε ε * M₃ ε ε * M₂ ε ε * M₁ ε ε - (1 - ε ^ 2 • curvature A p u v)) =O[𝓝[>] 0]
      fun ε : ℝ => ε ^ 3 := by
  have hn : ∀ w : E, (fun x => -lift A w x) = lift A (-w) := fun w => by
    funext x; simp [lift]
  have r₁ : Run (lift A u) (fun _ => (p, 1)) fun ε => (p + ε • u, M₁ ε ε) := by
    filter_upwards [h₁] with ε h
    exact ⟨_, by simp [h.start], by simp, h.run 1⟩
  have r₂ : Run (lift A v) (fun ε => (p + ε • u, M₁ ε ε))
      fun ε => (p + ε • u + ε • v, M₂ ε ε * M₁ ε ε) := by
    filter_upwards [h₂] with ε h
    exact ⟨_, by simp [h.start], rfl, h.run (M₁ ε ε)⟩
  have r₃ : Run (fun x => -lift A u x) (fun ε => (p + ε • u + ε • v, M₂ ε ε * M₁ ε ε))
      fun ε => (p + ε • v, M₃ ε ε * (M₂ ε ε * M₁ ε ε)) := by
    rw [hn]
    filter_upwards [h₃] with ε h
    exact ⟨_, by simp [h.start], by ext1; · simp; abel
                                    · simp, h.run (M₂ ε ε * M₁ ε ε)⟩
  have r₄ : Run (fun x => -lift A v x) (fun ε => (p + ε • v, M₃ ε ε * (M₂ ε ε * M₁ ε ε)))
      fun ε => (p, M₄ ε ε * (M₃ ε ε * (M₂ ε ε * M₁ ε ε))) := by
    rw [hn]
    filter_upwards [h₄] with ε h
    exact ⟨_, by simp [h.start], by ext1 <;> simp, h.run (M₃ ε ε * (M₂ ε ε * M₁ ε ε))⟩
  have j := (gap (lift_smooth hA u 1) (lift_smooth hA v 1) r₁ r₂ r₃ r₄).map
    (ContinuousLinearMap.snd ℝ E (G →L[ℝ] G))
  refine IsBigO.congr_left j fun ε => ?_
  have e : VectorField.lieBracket ℝ (lift A u) (lift A v) (p, 1) = (0, -curvature A p u v) := by
    rw [VectorField.lieBracket]
    simp only [lift, mul_one]
    rw [fderiv_lift hA, fderiv_lift hA]
    ext1
    · simp
    · simp only [curvature, Prod.snd_sub, mul_one, mul_neg]
      abel
  rw [e]
  simp only [ContinuousLinearMap.coe_snd', Prod.snd_zero, smul_zero, add_zero, smul_neg, mul_assoc]
  abel

/-- **The transports exist**: along a segment of a set on which the connection is continuous. -/
theorem transport_exists [FiniteDimensional ℝ G] {U : Set E} (hU : IsOpen U)
    (hA : ContinuousOn A U) {q w : E} {ε : ℝ} (h0 : 0 ≤ ε) (hs : ∀ s ∈ Icc 0 ε, q + s • w ∈ U) :
    ∃ M, IsTransport A q w ε M := by
  have hc : Continuous fun s : ℝ => q + s • w := by fun_prop
  have open' : ∀ s ∈ Icc 0 ε, ∃ δ > 0, ∀ x, |x - s| < δ → q + x • w ∈ U := fun s h => by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hU.preimage hc) s (hs s h)
    exact ⟨δ, hδ, fun x hx => hb (by rwa [mem_ball, Real.dist_eq])⟩
  obtain ⟨δ₁, h₁, b₁⟩ := open' 0 ⟨le_rfl, h0⟩
  obtain ⟨δ₂, h₂, b₂⟩ := open' ε ⟨h0, le_rfl⟩
  have hin : ∀ s ∈ Ioo (-δ₁) (ε + δ₂), q + s • w ∈ U := fun s h => by
    rcases lt_or_ge s 0 with h3 | h3
    · exact b₁ s (by rw [sub_zero, abs_lt]; exact ⟨h.1, h3.trans h₁⟩)
    · rcases le_or_gt s ε with h4 | h4
      · exact hs s ⟨h3, h4⟩
      · exact b₂ s (by rw [abs_lt]; constructor <;> linarith [h.2])
  have hB : ContinuousOn (fun s => -(ContinuousLinearMap.mul ℝ (G →L[ℝ] G) (A (q + s • w) w)))
      (Ioo (-δ₁) (ε + δ₂)) :=
    ((ContinuousLinearMap.mul ℝ (G →L[ℝ] G)).continuous.comp_continuousOn
      ((hA.comp hc.continuousOn hin).clm_apply continuousOn_const)).neg
  obtain ⟨M, hM0, hM⟩ := Riemann.linear_exists hB (t₀ := 0) ⟨by linarith, by linarith⟩ 1
  refine ⟨M, hM0, fun s h => ?_⟩
  exact ((hM s ⟨by linarith [h.1], by linarith [h.2]⟩).congr_deriv
    (by simp)).hasDerivWithinAt

end Transport

section Torsion
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {p u v : E}

/-- One side of the parallelogram: `γ` leaves `q` with the velocity `a` and transports its own
velocity `V` (an **autoparallel**), and it carries the vector `W` along, from `b`, by parallel
transport; `X' = -Γ(V, X)` for both. -/
structure IsSide (Γ : E → E →L[ℝ] E →L[ℝ] E) (ε : ℝ) (q a b : E) (γ V W : ℝ → E) : Prop where
  start : γ 0 = q ∧ V 0 = a ∧ W 0 = b
  velocity : ∀ s ∈ Icc 0 ε, HasDerivWithinAt γ (V s) (Icc 0 ε) s
  straight : ∀ s ∈ Icc 0 ε, HasDerivWithinAt V (-Γ (γ s) (V s) (V s)) (Icc 0 ε) s
  carried : ∀ s ∈ Icc 0 ε, HasDerivWithinAt W (-Γ (γ s) (V s) (W s)) (Icc 0 ε) s

/-- The field whose solutions are the sides of the parallelogram. -/
noncomputable def spray (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E × E × E) : E × E × E :=
  (x.2.1, -Γ x.1 x.2.1 x.2.1, -Γ x.1 x.2.1 x.2.2)

theorem spray_smooth (hΓ : ContDiffAt ℝ 2 Γ p) (a b : E) :
    ContDiffAt ℝ 2 (spray Γ) (p, a, b) := by
  have h1 : ContDiffAt ℝ 2 (fun x : E × E × E => Γ x.1) (p, a, b) :=
    hΓ.comp (p, a, b) contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun x : E × E × E => x.2.1) (p, a, b) :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have h3 : ContDiffAt ℝ 2 (fun x : E × E × E => x.2.2) (p, a, b) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  exact h2.prodMk (((h1.clm_apply h2).clm_apply h2).neg.prodMk ((h1.clm_apply h2).clm_apply h3).neg)

theorem fst_fderiv_spray (hΓ : ContDiffAt ℝ 2 Γ p) (a b : E) (h : E × E × E) :
    (fderiv ℝ (spray Γ) (p, a, b) h).1 = h.2.1 := by
  have h1 := ((spray_smooth hΓ a b).differentiableAt (by norm_num)).hasFDerivAt.fst
  have h2 : HasFDerivAt (fun x : E × E × E => (spray Γ x).1)
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) (p, a, b) :=
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).hasFDerivAt
  exact congrArg (fun L => L h) (h1.unique h2)

theorem IsSide.run {ε : ℝ} {q a b : E} {γ V W : ℝ → E} (h : IsSide Γ ε q a b γ V W) :
    ∀ s ∈ Icc 0 ε, HasDerivWithinAt (fun s => (γ s, V s, W s)) (spray Γ (γ s, V s, W s))
      (Icc 0 ε) s := fun s hs =>
  (h.velocity s hs).prodMk ((h.straight s hs).prodMk (h.carried s hs))

/-- Two sides of the parallelogram, first along `u`, then along the transported `v`. -/
theorem two_sides (hΓ : ContDiffAt ℝ 2 Γ p) {γ₁ V₁ W₁ γ₂ V₂ W₂ : ℝ → ℝ → E}
    (h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSide Γ ε p u v (γ₁ ε) (V₁ ε) (W₁ ε))
    (h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSide Γ ε (γ₁ ε ε) (W₁ ε ε) (V₁ ε ε) (γ₂ ε) (V₂ ε) (W₂ ε)) :
    Jet (fun ε => γ₂ ε ε) p (u + v)
      (-((1 / 2 : ℝ) • Γ p u u) - Γ p u v - (1 / 2 : ℝ) • Γ p v v) := by
  have r₁ : Run (spray Γ) (fun _ => (p, u, v)) fun ε => (γ₁ ε ε, V₁ ε ε, W₁ ε ε) := by
    filter_upwards [h₁] with ε h
    exact ⟨_, by simp [h.start.1, h.start.2.1, h.start.2.2], rfl, h.run⟩
  let σ : E × E × E →L[ℝ] E × E × E := (ContinuousLinearMap.fst ℝ E (E × E)).prod
    (((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).prod
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))))
  have hσ : ∀ x a b : E, σ (x, a, b) = (x, b, a) := fun _ _ _ => rfl
  have r₂ : Run (spray Γ) (fun ε => σ (γ₁ ε ε, V₁ ε ε, W₁ ε ε))
      fun ε => (γ₂ ε ε, V₂ ε ε, W₂ ε ε) := by
    filter_upwards [h₂] with ε h
    exact ⟨_, by simp [hσ, h.start.1, h.start.2.1, h.start.2.2], rfl, h.run⟩
  have j₁ := (jet_step (spray_smooth hΓ u v) (jet_const _) r₁).map σ
  rw [hσ] at j₁
  have j₂ := (jet_step (spray_smooth hΓ v u) j₁ r₂).map (ContinuousLinearMap.fst ℝ E (E × E))
  have hs : ∀ x : E × E × E, (σ x).1 = x.1 := fun _ => rfl
  have hs2 : ∀ x : E × E × E, (σ x).2.1 = x.2.2 := fun _ => rfl
  simp only [ContinuousLinearMap.coe_fst', map_zero, zero_add, Prod.fst_add, Prod.smul_fst, hs, hs2,
    fst_fderiv_spray hΓ] at j₂
  have e1 : ∀ a b : E, (spray Γ (p, a, b)).1 = a := fun _ _ => rfl
  have e2 : ∀ a b : E, (spray Γ (p, a, b)).2.1 = -Γ p a a := fun _ _ => rfl
  have e3 : ∀ a b : E, (spray Γ (p, a, b)).2.2 = -Γ p a b := fun _ _ => rfl
  rw [e1, e1, e2, e2, e3] at j₂
  have e : -((1 / 2 : ℝ) • Γ p u u) - Γ p u v - (1 / 2 : ℝ) • Γ p v v =
      (1 / 2 : ℝ) • -Γ p u u + -Γ p u v + (1 / 2 : ℝ) • -Γ p v v := by module
  rw [e]
  exact j₂

/-- **Torsion is the translation by which a loop fails to close.** Draw from `p` the sides `εu` and
`εv`, each an autoparallel that carries the other vector along. The parallelogram with the sides in
the order `v`, `u` ends at `ε² T(u, v) + O(ε³)` from the one in the order `u`, `v`, where
`T(u, v) = Γ(u, v) - Γ(v, u)` is the torsion. -/
theorem torsion_loop (hΓ : ContDiffAt ℝ 2 Γ p)
    {γ₁ V₁ W₁ γ₂ V₂ W₂ γ₃ V₃ W₃ γ₄ V₄ W₄ : ℝ → ℝ → E}
    (h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSide Γ ε p u v (γ₁ ε) (V₁ ε) (W₁ ε))
    (h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSide Γ ε (γ₁ ε ε) (W₁ ε ε) (V₁ ε ε) (γ₂ ε) (V₂ ε) (W₂ ε))
    (h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSide Γ ε p v u (γ₃ ε) (V₃ ε) (W₃ ε))
    (h₄ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSide Γ ε (γ₃ ε ε) (W₃ ε ε) (V₃ ε ε) (γ₄ ε) (V₄ ε) (W₄ ε)) :
    (fun ε => γ₄ ε ε - γ₂ ε ε - ε ^ 2 • (Γ p u v - Γ p v u)) =O[𝓝[>] 0]
      fun ε : ℝ => ε ^ 3 := by
  have a := two_sides hΓ h₁ h₂
  have b := two_sides hΓ h₃ h₄
  refine (b.sub a).congr_left fun ε => ?_
  module

end Torsion

end Small

/-! ## The boundary of a region -/

section Region
open Set Filter Topology MeasureTheory Interval
open IntroStokes (ru rv patch_velocities mixed_patch side edge Gluing square)

section Forms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integral of a 1-form `α` along the curve `γ`, `0 ≤ t ≤ 1`. -/
noncomputable def along (α : V → V →L[ℝ] ℝ) (γ : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, α (γ t) (deriv γ t)

/-- The derivative `dα(v, w) = Dα(v)(w) - Dα(w)(v)` of a 1-form at the point `p`. -/
noncomputable def ext (α : V → V →L[ℝ] ℝ) (p v w : V) : ℝ :=
  fderiv ℝ α p v w - fderiv ℝ α p w v

/-- The integral of `dα` over the patch `r` of the unit square. -/
noncomputable def sweep (α : V → V →L[ℝ] ℝ) (r : ℝ × ℝ → V) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ext α (r (u, v)) (ru r (u, v)) (rv r (u, v))

theorem along_reversed (α : V → V →L[ℝ] ℝ) (γ : ℝ → V) :
    along α (fun t => γ (1 - t)) = -along α γ := by
  have h : ∀ t, α (γ (1 - t)) (deriv (fun t => γ (1 - t)) t) =
      -(fun s => α (γ s) (deriv γ s)) (1 - t) := by
    intro t
    rw [deriv_comp_const_sub, map_neg]
  unfold along
  simp only [h]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
    (fun s => α (γ s) (deriv γ s)) 1]
  simp

/-- **Stokes' formula for a 1-form on one patch** of class `C²`. -/
theorem form_patch {α : V → V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U) (hα : ContDiffOn ℝ 1 α U)
    {r : ℝ × ℝ → V} (hr : ∀ p ∈ square, ContDiffAt ℝ 2 r p) (hm : MapsTo r square U) :
    sweep α r = ∑ k, along α (fun t => r (side k t)) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hαat : ∀ p ∈ square, ContDiffAt ℝ 1 α (r p) := fun p hp =>
    hα.contDiffAt (hU.mem_nhds (hm hp))
  have hαr : ∀ p ∈ square, ContDiffAt ℝ 1 (fun q => α (r q)) p := fun p hp =>
    (hαat p hp).comp p ((hr p hp).of_le one_le_two)
  have su : ∀ p ∈ square, ContDiffAt ℝ 1 (ru r) p := fun p hp =>
    ((hr p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have sv : ∀ p ∈ square, ContDiffAt ℝ 1 (rv r) p := fun p hp =>
    ((hr p hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hQ : ∀ p ∈ square, ContDiffAt ℝ 1 (fun q => α (r q) (rv r q)) p := fun p hp =>
    (hαr p hp).clm_apply (sv p hp)
  have hP : ∀ p ∈ square, ContDiffAt ℝ 1 (fun q => α (r q) (ru r q)) p := fun p hp =>
    (hαr p hp).clm_apply (su p hp)
  have hdα : ∀ p ∈ square, ∀ w, fderiv ℝ (fun q => α (r q)) p w =
      fderiv ℝ α (r p) (fderiv ℝ r p w) := by
    intro p hp w
    have := ((hαat p hp).differentiableAt hone).hasFDerivAt.comp p
      ((hr p hp).differentiableAt (by norm_num)).hasFDerivAt
    rw [show (fun q => α (r q)) = α ∘ r from rfl, this.fderiv]
    rfl
  have hdQ : ∀ p ∈ square, fderiv ℝ (fun q => α (r q) (rv r q)) p (1, 0) =
      α (r p) (ru (rv r) p) + fderiv ℝ α (r p) (ru r p) (rv r p) := by
    intro p hp
    rw [fderiv_clm_apply ((hαr p hp).differentiableAt hone) ((sv p hp).differentiableAt hone)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      hdα p hp]
    rfl
  have hdP : ∀ p ∈ square, fderiv ℝ (fun q => α (r q) (ru r q)) p (0, 1) =
      α (r p) (rv (ru r) p) + fderiv ℝ α (r p) (rv r p) (ru r p) := by
    intro p hp
    rw [fderiv_clm_apply ((hαr p hp).differentiableAt hone) ((su p hp).differentiableAt hone)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      hdα p hp]
    rfl
  have hI : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le h01
  have hin : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1),
      x ∈ square := by
    rw [min_eq_left h01, max_eq_right h01]
    exact fun x hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hg := integral2_divergence_prod_of_hasFDerivAt
    (fun q => α (r q) (rv r q)) (fun q => -α (r q) (ru r q))
    (fun p => fderiv ℝ (fun q => α (r q) (rv r q)) p)
    (fun p => -fderiv ℝ (fun q => α (r q) (ru r q)) p) 0 0 1 1
    (by rw [hI]; exact fun p hp => (hQ p hp).continuousAt.continuousWithinAt)
    (by rw [hI]; exact fun p hp => (hP p hp).continuousAt.neg.continuousWithinAt)
    (fun p hp => ((hQ p (hin p hp)).differentiableAt hone).hasFDerivAt)
    (fun p hp => ((hP p (hin p hp)).differentiableAt hone).hasFDerivAt.neg)
    (by
      rw [hI]
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
      intro p hp
      have h1 := ((hQ p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
      have h2 := ((hP p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
      exact ((h1.clm_apply continuousAt_const).add
        (h2.neg.clm_apply continuousAt_const)).continuousWithinAt)
  have hL : sweep α r = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (fderiv ℝ (fun q => α (r q) (rv r q)) (u, v) (1, 0)
        + (-fderiv ℝ (fun q => α (r q) (ru r q)) (u, v)) (0, 1)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [hI] at hu hv
    have hp : (u, v) ∈ square := ⟨hu, hv⟩
    simp only [ext, neg_apply, hdQ _ hp, hdP _ hp, mixed_patch (hr _ hp)]
    ring
  have bu : ∀ s ∈ Icc (0 : ℝ) 1, along α (fun u => r (u, s)) =
      ∫ u in (0 : ℝ)..1, α (r (u, s)) (ru r (u, s)) := by
    intro s hs
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [hI] at hu
    simp only [(patch_velocities ((hr (u, s) ⟨hu, hs⟩).differentiableAt (by norm_num))).1.deriv]
  have bv : ∀ s ∈ Icc (0 : ℝ) 1, along α (fun v => r (s, v)) =
      ∫ v in (0 : ℝ)..1, α (r (s, v)) (rv r (s, v)) := by
    intro s hs
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [hI] at hv
    simp only [(patch_velocities ((hr (s, v) ⟨hs, hv⟩).differentiableAt (by norm_num))).2.deriv]
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 h01
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 h01
  have r2 := along_reversed α fun u => r (u, 1)
  have r3 := along_reversed α fun v => r (0, v)
  rw [hL, hg, Fin.sum_univ_four]
  simp only [side]
  rw [r2, r3, bu 0 m0, bu 1 m1, bv 0 m0, bv 1 m1]
  simp only [intervalIntegral.integral_neg]
  ring

/-- **Stokes' formula for a 1-form** on a surface glued from finitely many patches: the inner sides
cancel, and the outer sides are the boundary. -/
theorem form_stokes {ι : Type*} [Fintype ι] [DecidableEq ι] {α : V → V →L[ℝ] ℝ} {U : Set V}
    (hU : IsOpen U) (hα : ContDiffOn ℝ 1 α U) {r : ι → ℝ × ℝ → V}
    (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p) (hm : ∀ i, MapsTo (r i) square U)
    (g : Gluing r) : ∑ i, sweep α (r i) = ∑ e ∈ g.innerᶜ, along α (edge r e) := by
  have h1 : ∑ i, sweep α (r i) = ∑ e, along α (edge r e) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => form_patch hU hα (hr i) (hm i)
  have h2 : ∑ e ∈ g.inner, along α (edge r e) = 0 := by
    have hneg : ∀ e ∈ g.inner, along α (edge r (g.mate e)) = -along α (edge r e) := by
      intro e he
      have h : edge r (g.mate e) = fun t => edge r e (1 - t) := funext (g.opposite e he)
      rw [h, along_reversed]
    have hsum : ∑ e ∈ g.inner, along α (edge r e) =
        ∑ e ∈ g.inner, along α (edge r (g.mate e)) :=
      (Finset.sum_bij' (fun e _ => g.mate e) (fun e _ => g.mate e)
        g.mate_inner g.mate_inner g.mate_mate g.mate_mate fun _ _ => rfl).symm
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hsum
    linarith
  rw [h1, ← Finset.sum_add_sum_compl g.inner, h2, zero_add]

/-- The transport of a complex number along a curve: `z' = i f z` gives `z(1) = e^{i ∫ f} z(0)`. -/
theorem phase {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {Z : ℝ → ℂ}
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (Complex.I * f t * Z t) (Icc 0 1) t) :
    Z 1 = Complex.exp (Complex.I * (∫ t in (0 : ℝ)..1, f t : ℝ)) * Z 0 := by
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f t)
      (Icc 0 1) t := by
    intro t ht
    have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    refine intervalIntegral.integral_hasDerivWithinAt_right
      ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t => Complex.exp (-(Complex.I * (∫ x in (0 : ℝ)..t, f x : ℝ))) * Z t) 0
      (Icc 0 1) t := by
    intro t ht
    have h1 := (((hφ t ht).ofReal_comp.const_mul Complex.I).neg.cexp).mul (hZ t ht)
    refine h1.congr_deriv ?_
    ring
  have hc := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hW t ht).differentiableWithinAt) (fun t ht => by
      have h := (hW t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [h]; ext; simp) (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  simp only [intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Complex.exp_add]
  simp

end Forms

section Line
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sides of the square are run with constant velocities. -/
theorem hasDerivAt_side (k : Fin 4) : ∃ w : ℝ × ℝ, ∀ t, HasDerivAt (side k) w t := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - t) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub 1
  fin_cases k
  · exact ⟨(1, 0), fun t => (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))⟩
  · exact ⟨(0, 1), fun t => (hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_id t)⟩
  · exact ⟨(-1, 0), fun t => (h t).prodMk (hasDerivAt_const t (1 : ℝ))⟩
  · exact ⟨(0, -1), fun t => (hasDerivAt_const t (0 : ℝ)).prodMk (h t)⟩

theorem side_mem (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : side k t ∈ square := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  fin_cases k
  exacts [⟨ht, h0⟩, ⟨h1, ht⟩, ⟨ht', h1⟩, ⟨h0, ht'⟩]

/-- The form is continuous along every side of a patch. -/
theorem continuousOn_side {α : V → V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U)
    (hα : ContDiffOn ℝ 1 α U) {r : ℝ × ℝ → V} (hr : ∀ p ∈ square, ContDiffAt ℝ 2 r p)
    (hm : MapsTo r square U) (k : Fin 4) :
    ContinuousOn (fun t => α (r (side k t)) (deriv (fun t => r (side k t)) t)) (Icc 0 1) := by
  obtain ⟨w, hw⟩ := hasDerivAt_side k
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => r (side k t)) t = fderiv ℝ r (side k t) w :=
    fun t ht => (((hr _ (side_mem k ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (hw t)).deriv
  have hc : ContinuousOn (fun t => α (r (side k t)) (fderiv ℝ r (side k t) w)) (Icc 0 1) := by
    intro t ht
    have hs := side_mem k ht
    have c0 : ContinuousAt (side k) t := (hw t).continuousAt
    have c1 : ContinuousAt (fun t => α (r (side k t))) t :=
      ContinuousAt.comp (f := fun t => r (side k t)) (g := α)
        (hα.contDiffAt (hU.mem_nhds (hm hs))).continuousAt
        (ContinuousAt.comp (f := side k) (g := r) (hr _ hs).continuousAt c0)
    have c2 : ContinuousAt (fun t => fderiv ℝ r (side k t)) t :=
      ContinuousAt.comp (f := side k) (g := fderiv ℝ r)
        ((hr _ hs).fderiv_right (m := 1) (by norm_num)).continuousAt c0
    exact (c1.clm_apply (c2.clm_apply continuousAt_const)).continuousWithinAt
  exact hc.congr fun t ht => by simp only [hd t ht]

/-- **The boundary of a glued surface as one closed path**: its outer sides `e 0, …, e (n - 1)`,
each beginning where the one before it ends; `e n` is `e 0` again. -/
structure Rim {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ × ℝ → V} (g : Gluing r) (n : ℕ)
    (e : ℕ → ι × Fin 4) : Prop where
  inj : InjOn e (Finset.range n)
  all : (Finset.range n).image e = g.innerᶜ
  meet : ∀ k < n, edge r (e (k + 1)) 0 = edge r (e k) 1
  back : e n = e 0

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- One patch alone: its four sides, one after the other, are a closed path. -/
theorem one_patch (r : ℝ × ℝ → V) :
    Rim (r := fun _ : Unit => r) ⟨∅, id, by simp, by simp, by simp⟩ 4
      fun k => ((), Fin.ofNat 4 k) where
  inj := by
    intro i hi j hj h
    have hi' : i < 4 := by simpa using hi
    have hj' : j < 4 := by simpa using hj
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h (by decide)
  all := by
    change (Finset.range 4).image (fun k => ((), Fin.ofNat 4 k)) = (∅ : Finset (Unit × Fin 4))ᶜ
    decide
  meet := by
    intro k hk
    interval_cases k <;> simp [edge, side]
  back := rfl

/-- **The holonomy of a complex line.** Let `A = -iα` be the connection form of a line bundle in a
frame, and `D` a surface glued from finitely many patches with the boundary `e 0, …, e (n - 1)`. If
`Z k` is carried parallel along the side `e k` and `Z (k + 1)` starts where `Z k` ends, the vector
comes back turned by the angle `∮ α = ∬_D dα`. -/
theorem line_holonomy {ι : Type*} [Fintype ι] [DecidableEq ι] {α : V → V →L[ℝ] ℝ} {U : Set V}
    (hU : IsOpen U) (hα : ContDiffOn ℝ 1 α U) {r : ι → ℝ × ℝ → V}
    (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p) (hm : ∀ i, MapsTo (r i) square U)
    {g : Gluing r} {n : ℕ} {e : ℕ → ι × Fin 4} (b : Rim g n e) {Z : ℕ → ℝ → ℂ}
    (hZ : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Z k)
      (Complex.I * α (edge r (e k) t) (deriv (edge r (e k)) t) * Z k t) (Icc 0 1) t)
    (next : ∀ k < n, Z (k + 1) 0 = Z k 1) :
    Z n 0 = Complex.exp (Complex.I * (∑ k ∈ Finset.range n, along α (edge r (e k)) : ℝ)) * Z 0 0 ∧
      Z n 0 = Complex.exp (Complex.I * (∑ i, sweep α (r i) : ℝ)) * Z 0 0 := by
  have h : ∀ m ≤ n, Z m 0 =
      Complex.exp (Complex.I * (∑ k ∈ Finset.range m, along α (edge r (e k)) : ℝ)) * Z 0 0 := by
    intro m
    induction m with
    | zero => intro; simp
    | succ m ih =>
      intro hmn
      have hlt : m < n := hmn
      have hc := continuousOn_side hU hα (hr (e m).1) (hm (e m).1) (e m).2
      have hp := phase (f := fun t => α (edge r (e m) t) (deriv (edge r (e m)) t)) hc (hZ m hlt)
      rw [next m hlt, hp, ih hlt.le, Finset.sum_range_succ, ← mul_assoc, ← Complex.exp_add,
        Complex.ofReal_add, mul_add, add_comm]
      rfl
  refine ⟨h n le_rfl, ?_⟩
  rw [h n le_rfl, form_stokes hU hα hr hm g, ← b.all,
    Finset.sum_image fun i hi j hj => b.inj hi hj]

end Line

section Burgers
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **The coframe dual to a parallel frame is parallel.** The frame `f x : G → E` and the coframe
`θ x : E → G` are inverse to each other, and every column of the frame has the covariant derivative
zero, `D(f a)(X) + Γ(X, f a) = 0`. Then `Dθ(X)(Y) = θ(Γ(X, Y))`. -/
theorem coframe_parallel {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    {f : E → G →L[ℝ] E} {θ : E → E →L[ℝ] G} (df : DifferentiableOn ℝ f U)
    (dθ : DifferentiableOn ℝ θ U) (left : ∀ x ∈ U, ∀ a, θ x (f x a) = a)
    (right : ∀ x ∈ U, ∀ X, f x (θ x X) = X)
    (par : ∀ x ∈ U, ∀ a X, fderiv ℝ f x X a + Γ x X (f x a) = 0) {x : E} (hx : x ∈ U) (X Y : E) :
    fderiv ℝ θ x X Y = θ x (Γ x X Y) := by
  have h1 := (df.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have h2 := (dθ.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have h3 := h2.clm_apply (h1.clm_apply (hasFDerivAt_const (θ x Y) x))
  have h4 : HasFDerivAt (fun q => θ q (f q (θ x Y))) (0 : E →L[ℝ] G) x :=
    (hasFDerivAt_const (θ x Y) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun q hq => left q hq _)
  have h5 := congrArg (fun L : E →L[ℝ] G => L X) (h3.unique h4)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, right x hx] at h5
  have h6 := eq_neg_of_add_eq_zero_left (par x hx (θ x Y) X)
  rw [right x hx] at h6
  rw [h6, map_neg] at h5
  exact (neg_add_eq_zero.1 h5).symm

/-- **Cartan's first structure equation in a parallel frame**: `dθ(X, Y) = θ(T(X, Y))`, where
`T(X, Y) = Γ(X, Y) - Γ(Y, X)` is the torsion. -/
theorem first_structure {Γ : E → E →L[ℝ] E →L[ℝ] E} {θ : E → E →L[ℝ] G} {x : E}
    (dθ : DifferentiableAt ℝ θ x) (par : ∀ X Y, fderiv ℝ θ x X Y = θ x (Γ x X Y))
    (l : G →L[ℝ] ℝ) (X Y : E) :
    ext (fun q => l ∘L θ q) x X Y = l (θ x (Γ x X Y - Γ x Y X)) := by
  have h : ∀ X Y, fderiv ℝ (fun q => l ∘L θ q) x X Y = l (fderiv ℝ θ x X Y) := by
    intro X Y
    have h1 := (hasFDerivAt_const l x).clm_comp dθ.hasFDerivAt
    rw [h1.fderiv]
    simp
  rw [ext, h, h, par, par, map_sub, map_sub]

/-- **The Burgers vector is the torsion inside.** For a flat connection with a parallel coframe `θ`
the circuit `∮ θ` around the boundary of a surface glued from finitely many patches is the integral
of the torsion over the surface, in every component `l`. -/
theorem burgers {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {θ : E → E →L[ℝ] G} {U : Set E} (hU : IsOpen U) (hθ : ContDiffOn ℝ 1 θ U)
    (par : ∀ x ∈ U, ∀ X Y, fderiv ℝ θ x X Y = θ x (Γ x X Y)) {r : ι → ℝ × ℝ → E}
    (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p) (hm : ∀ i, MapsTo (r i) square U)
    (g : Gluing r) (l : G →L[ℝ] ℝ) :
    ∑ e ∈ g.innerᶜ, along (fun x => l ∘L θ x) (edge r e) =
      ∑ i, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, l (θ (r i (u, v))
        (Γ (r i (u, v)) (ru (r i) (u, v)) (rv (r i) (u, v)) -
          Γ (r i (u, v)) (rv (r i) (u, v)) (ru (r i) (u, v)))) := by
  have hα : ContDiffOn ℝ 1 (fun x => l ∘L θ x) U := contDiffOn_const.clm_comp hθ
  rw [← form_stokes hU hα hr hm g]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine intervalIntegral.integral_congr fun u hu => ?_
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hu hv
  have hx := hm i (show (u, v) ∈ square from ⟨hu, hv⟩)
  exact first_structure ((hθ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
    (par _ hx) l _ _

end Burgers

section Pieces

/-- The Jacobian `x_u y_v - y_u x_v` of a patch of the plane. -/
noncomputable def jac (r : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (ru r p).1 * (rv r p).2 - (ru r p).2 * (rv r p).1

theorem det_eq_jac (r : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : (fderiv ℝ r p).det = jac r p := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.coe_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one, jac, ru, rv]
  ring

/-- The inside of the unit square. -/
def inside : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

theorem inside_subset : inside ⊆ square := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem inside_ae : (inside : Set (ℝ × ℝ)) =ᵐ[volume] square := by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

/-- The sides of a patch have no area. -/
theorem image_ae {r : ℝ × ℝ → ℝ × ℝ} (hr : ∀ p ∈ square, DifferentiableAt ℝ r p) :
    (r '' inside : Set (ℝ × ℝ)) =ᵐ[volume] r '' square := by
  have h0 : volume (square \ inside) = 0 := (ae_eq_set.1 inside_ae).2
  have h1 : volume (r '' (square \ inside)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun p hp => (hr p hp.1).differentiableWithinAt) h0
  refine ae_eq_set.2 ⟨?_, measure_mono_null ?_ h1⟩
  · rw [sdiff_eq_empty.2 (image_mono inside_subset), measure_empty]
  · rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
    exact ⟨p, ⟨hp, fun hi => hn ⟨p, hi, rfl⟩⟩, rfl⟩

/-- An integral over one patch of the plane, in the coordinates of the patch. -/
theorem patch_integral {r : ℝ × ℝ → ℝ × ℝ} (hr : ∀ p ∈ square, ContDiffAt ℝ 1 r p)
    (inj : InjOn r inside) (pos : ∀ p ∈ inside, 0 ≤ jac r p) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (r '' square)) :
    ∫ p in r '' square, f p =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (r (u, v)) * jac r (u, v) := by
  have hd : ∀ p ∈ square, DifferentiableAt ℝ r p := fun p hp =>
    (hr p hp).differentiableAt (by norm_num)
  have hm : MeasurableSet inside := measurableSet_Ioo.prod measurableSet_Ioo
  have hc : ContinuousOn (fun p => f (r p) * jac r p) square := by
    have h1 : ContinuousOn r square := fun p hp => (hr p hp).continuousAt.continuousWithinAt
    have h2 : ∀ w : ℝ × ℝ, ContinuousOn (fun p => fderiv ℝ r p w) square := fun w p hp =>
      (((hr p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    exact (hf.comp h1 (mapsTo_image r square)).mul
      (((h2 _).fst.mul (h2 _).snd).sub ((h2 _).snd.mul (h2 _).fst))
  have hi : IntegrableOn (fun p => f (r p) * jac r p) square (volume.prod volume) :=
    hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← setIntegral_congr_set (image_ae hd),
    integral_image_eq_integral_abs_det_fderiv_smul volume hm
      (fun p hp => (hd p (inside_subset hp)).hasFDerivAt.hasFDerivWithinAt) inj f]
  have h1 : ∫ p in inside, |(fderiv ℝ r p).det| • f (r p) = ∫ p in inside, f (r p) * jac r p :=
    setIntegral_congr_fun hm fun p hp => by
      simp only [det_eq_jac, abs_of_nonneg (pos p hp), smul_eq_mul, mul_comm]
  rw [h1, setIntegral_congr_set inside_ae, Measure.volume_eq_prod, square, setIntegral_prod _ hi]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- **A region of the plane cut into patches**, as in `IntroStokes.IsCutInto`. The patches are of
class `C²` up to the rim, one-to-one and with a positive Jacobian inside, they do not overlap, and
they fill `D` up to a set of area zero. -/
structure IsCutInto {ι : Type*} (D : Set (ℝ × ℝ)) (r : ι → ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p
  one_to_one : ∀ i, InjOn (r i) inside
  positive : ∀ i, ∀ p ∈ inside, 0 < jac (r i) p
  apart : Pairwise fun i j => Disjoint (r i '' inside) (r j '' inside)
  fill : (D : Set (ℝ × ℝ)) =ᵐ[volume] ⋃ i, r i '' inside

/-- **An integral over a region** is the sum of the integrals over its patches. -/
theorem region_integral {ι : Type*} [Fintype ι] {D : Set (ℝ × ℝ)} {r : ι → ℝ × ℝ → ℝ × ℝ}
    (hD : IsCutInto D r) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (⋃ i, r i '' square)) :
    ∫ p in D, f p =
      ∑ i, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (r i (u, v)) * jac (r i) (u, v) := by
  have hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 1 (r i) p := fun i p hp =>
    (hD.smooth i p hp).of_le one_le_two
  have hq : IsCompact (square : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hK : ∀ i, IsCompact (r i '' square) := fun i =>
    hq.image_of_continuousOn fun p hp => (hr i p hp).continuousAt.continuousWithinAt
  have ha : ∀ i, (r i '' inside : Set (ℝ × ℝ)) =ᵐ[volume] r i '' square := fun i =>
    image_ae fun p hp => (hr i p hp).differentiableAt (by norm_num)
  have hd : Pairwise (Function.onFun (AEDisjoint volume) fun i => r i '' square) := fun i j hij =>
    ((hD.apart hij).aedisjoint (μ := volume)).congr (ha i).symm (ha j).symm
  rw [setIntegral_congr_set (hD.fill.trans (EventuallyEqSet.iUnion ha)),
    integral_iUnion_ae (fun i => (hK i).measurableSet.nullMeasurableSet) hd
    (hf.integrableOn_compact (isCompact_iUnion hK)), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => patch_integral (hr i) (hD.one_to_one i)
    (fun p hp => (hD.positive i p hp).le) (hf.mono (subset_iUnion (fun i => r i '' square) i))

end Pieces

section Surface

/-- In the plane `dα(v, w)` is the density `dα(∂₁, ∂₂)` times the area of the parallelogram. -/
theorem ext_plane (α : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ) (p v w : ℝ × ℝ) :
    ext α p v w = ext α p (1, 0) (0, 1) * (v.1 * w.2 - v.2 * w.1) := by
  have h : ∀ z : ℝ × ℝ, z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := fun z => by
    ext <;> simp
  rw [ext, h v, h w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, ext]
  ring

/-- The integrals of `dα` over the patches of a region of the plane add up to the integral over the
region. -/
theorem sweep_region {ι : Type*} [Fintype ι] {α : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hα : ContDiffOn ℝ 1 α U) {D : Set (ℝ × ℝ)} {r : ι → ℝ × ℝ → ℝ × ℝ}
    (hD : IsCutInto D r) (hm : ∀ i, MapsTo (r i) square U) :
    ∑ i, sweep α (r i) = ∫ p in D, ext α p (1, 0) (0, 1) := by
  have hf : ContinuousOn (fun p => ext α p (1, 0) (0, 1)) (⋃ i, r i '' square) := by
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h := ((hα.contDiffAt (hU.mem_nhds (hm i hq))).fderiv_right (m := 0)
      (by norm_num)).continuousAt
    exact (((h.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((h.clm_apply continuousAt_const).clm_apply continuousAt_const)).continuousWithinAt
  rw [region_integral hD hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sweep, ext_plane α (r i _) (ru (r i) _), jac]

variable (g : SurfaceMetric)

/-- The connection form of a surface in the frame of `SurfaceMetric.frame`, with the sign for which
a parallel vector satisfies `ζ' = iα(c')ζ`. -/
noncomputable def conn (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  -(g.om1 p • ContinuousLinearMap.fst ℝ ℝ ℝ + g.om2 p • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem conn_smooth {U : Set (ℝ × ℝ)} (reg : ∀ p ∈ U, g.Regular p) :
    ContDiffOn ℝ 1 (conn g) U := fun p hp =>
  (((g.contDiffAt_om (reg p hp)).1.smul contDiffAt_const).add
    ((g.contDiffAt_om (reg p hp)).2.smul contDiffAt_const)).neg.contDiffWithinAt

/-- The density of the curvature: `dα(∂₁, ∂₂) = K√W`. -/
theorem ext_conn {p : ℝ × ℝ} (h : g.Regular p) :
    ext (conn g) p (1, 0) (0, 1) = g.K p * √(g.W p) := by
  obtain ⟨c1, c2⟩ := g.contDiffAt_om h
  have d1 := (c1.differentiableAt (by norm_num)).hasFDerivAt
  have d2 := (c2.differentiableAt (by norm_num)).hasFDerivAt
  have d := ((d1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (d2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).neg
  obtain ⟨hE, hF, hG, h0, hW⟩ := h
  obtain ⟨a, b, ha, hb, hab⟩ := g.d_omega hE hF hG h0 hW
  have e1 := (SurfaceMetric.hasDerivAt_dU (c2.differentiableAt (by norm_num))).unique ha
  have e2 := (SurfaceMetric.hasDerivAt_dV (c1.differentiableAt (by norm_num))).unique hb
  have hd : HasFDerivAt (conn g) _ p := d
  rw [ext, hd.fderiv]
  simp only [SurfaceMetric.dU, SurfaceMetric.dV] at e1 e2
  simp only [neg_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, e1, e2]
  linarith

/-- The curvature inside a region cut into patches, as an integral of the connection form. -/
theorem sweep_conn {ι : Type*} [Fintype ι] {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (reg : ∀ p ∈ U, g.Regular p) {D : Set (ℝ × ℝ)} {r : ι → ℝ × ℝ → ℝ × ℝ} (hD : IsCutInto D r)
    (hm : ∀ i, MapsTo (r i) square U) :
    ∑ i, sweep (conn g) (r i) = ∫ p in D, g.K p * √(g.W p) := by
  have hk : ∀ i, ∀ p ∈ square, ext (conn g) (r i p) (1, 0) (0, 1) =
      g.K (r i p) * √(g.W (r i p)) := fun i p hp => ext_conn g (reg _ (hm i hp))
  rw [sweep_region hU (conn_smooth g reg) hD hm, ← setIntegral_congr_set hD.fill.symm,
    ← setIntegral_congr_set hD.fill.symm]
  refine setIntegral_congr_fun (MeasurableSet.iUnion fun i => ?_) fun p hp => ?_
  · exact (measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn
      (fun p hp => (hD.smooth i p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
        hp)).continuousAt.continuousWithinAt) (hD.one_to_one i)
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact hk i q (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)

/-- **Holonomy is the enclosed curvature.** The region `D` of the chart is cut into finitely many
patches, and its boundary is the closed path of their outer sides, run with `D` on the left. A
tangent vector `Z` that is carried parallel once around the boundary comes back turned, in the
orthonormal frame at the starting point, by the angle `∬_D K dA`. -/
theorem rim_holonomy {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (reg : ∀ p ∈ U, g.Regular p) {D : Set (ℝ × ℝ)} {r : ι → ℝ × ℝ → ℝ × ℝ} (hD : IsCutInto D r)
    (hm : ∀ i, MapsTo (r i) square U) {G : Gluing r} {n : ℕ} {e : ℕ → ι × Fin 4} (b : Rim G n e)
    {Z : ℕ → ℝ → ℝ × ℝ}
    (hZ : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1,
      g.Parallel (edge r (e k)) (deriv (edge r (e k))) (Z k) t)
    (next : ∀ k < n, Z (k + 1) 0 = Z k 1) :
    g.frame (edge r (e 0) 0) (Z n 0) =
      Complex.exp (Complex.I * (∫ p in D, g.K p * √(g.W p) : ℝ)) *
        g.frame (edge r (e 0) 0) (Z 0 0) := by
  have key := (line_holonomy hU (conn_smooth g reg) hD.smooth hm b
    (Z := fun k t => g.frame (edge r (e k) t) (Z k t)) (fun k hk t ht => ?_)
    (fun k hk => by simp only [b.meet k hk, next k hk])).2
  · simp only [b.back] at key
    rw [key, sweep_conn g hU reg hD hm]
  · have hs := side_mem (e k).2 ht
    obtain ⟨w, hw⟩ := hasDerivAt_side (e k).2
    have hc : HasDerivAt (edge r (e k)) (deriv (edge r (e k)) t) t :=
      ((((hD.smooth (e k).1 _ hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (hw t)).differentiableAt).hasDerivAt
    obtain ⟨hE, hF, hG, h0, hW⟩ := reg _ (hm (e k).1 hs)
    refine ((g.hasDerivAt_frame (hE.differentiableAt (by norm_num))
      (hF.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num)) h0 hW hc
      (hZ k hk t ht)).congr_deriv ?_).hasDerivWithinAt
    simp only [conn, neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    push_cast
    ring

end Surface

end Region

end Loops
