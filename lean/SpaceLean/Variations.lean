import Mathlib

/-!
# The calculus of variations: from the action to its equation, its symmetries and Hamilton's form

Lessons `qm_math_toolbox` (RP `euler-lagrange` and `noether-momentum`),
`lagrangian_mechanics_inertia` and `hamiltonian_quantum_transition`.

Mathlib has neither an action nor the Euler–Lagrange equation. Here they are defined for a
Lagrangian `L(x, v, t)` on any real normed space `E`, finite-dimensional or not, and for paths of
the class `C²`. The derivatives `∂L/∂x` and `∂L/∂v` (`dX`, `dV`) are covectors.

* **Hamilton's principle.** The derivative of the action along a variation that vanishes at both
  ends is `∫ (∂L/∂x - d/dt ∂L/∂v) · ξ` (`first_variation`), and a path is critical among the paths
  with the same ends exactly when it solves the Euler–Lagrange equation (`critical_iff`); in
  coordinates that is one equation for each of them (`eulerLagrange_coord`).
* **Symmetry.** Noether's theorem for a family of maps that leaves `L` unchanged (`noether`), with
  its infinitesimal form (`noether_field`); a coordinate that `L` does not contain (`cyclic`); the
  energy (`energy_rate`).
* **Geodesics.** The critical paths of the energy of a metric of any signature are its geodesics,
  with Christoffel symbols made of the first derivatives of the metric (`geodesic_iff`,
  `geodesic_critical`); their speed is constant (`geodesic_speed`).
* **Hamilton's form.** The Legendre transform is a greatest value (`legendre_greatest`); a path
  solves the Euler–Lagrange equation of `L` exactly when it solves Hamilton's equations of
  `H = p · v - L` (`legendre_hamilton`), and these are the Euler–Lagrange equations of
  `p · q' - H` in the phase space (`hamilton_iff`). Noether's theorem with the bracket
  `{H, Q} = 0` is `noether_hamiltonian`.
* **Examples.** Newton's equation (`newton_iff`, `newton_line`), the pendulum (`pendulum`), and the
  momentum on a circle, a whole multiple of `ħ` (`momentum_on_circle`).

Paths and variations are functions on the whole line; on `[a, b]` this is no restriction, because a
path of the class `C²` on a closed interval extends beyond its ends.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval

namespace Variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The action and its first variation -/

/-- The partial derivative `∂L/∂x` of a Lagrangian `L(x, v, t)`, a covector: the force. -/
noncomputable def dX (L : E × E × ℝ → ℝ) (p : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L p).comp (ContinuousLinearMap.inl ℝ E (E × ℝ))

/-- The partial derivative `∂L/∂v`, a covector: the momentum. -/
noncomputable def dV (L : E × E × ℝ → ℝ) (p : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L p).comp
    ((ContinuousLinearMap.inr ℝ E (E × ℝ)).comp (ContinuousLinearMap.inl ℝ E ℝ))

/-- The partial derivative `∂L/∂t`. -/
noncomputable def dT (L : E × E × ℝ → ℝ) (p : E × E × ℝ) : ℝ := fderiv ℝ L p (0, 0, 1)

/-- The place, the velocity and the time of a path: `(φ(t), φ'(t), t)`. -/
noncomputable def jet (φ : ℝ → E) (t : ℝ) : E × E × ℝ := (φ t, deriv φ t, t)

/-- The **action** `S(φ) = ∫ L(φ, φ', t) dt`. -/
noncomputable def action (L : E × E × ℝ → ℝ) (a b : ℝ) (φ : ℝ → E) : ℝ :=
  ∫ t in a..b, L (jet φ t)

/-- The momentum `p(t) = ∂L/∂v (φ, φ', t)` along a path. -/
noncomputable def momentum (L : E × E × ℝ → ℝ) (φ : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  dV L (jet φ t)

/-- **The Euler–Lagrange equation** at the time `t`: the momentum changes at the rate `∂L/∂x`. -/
def EulerLagrange (L : E × E × ℝ → ℝ) (φ : ℝ → E) (t : ℝ) : Prop :=
  HasDerivAt (momentum L φ) (dX L (jet φ t)) t

/-- In coordinates the Euler–Lagrange equation is one equation for each of them:
`d/dt ∂L/∂vᵢ = ∂L/∂xᵢ`. -/
theorem eulerLagrange_coord {n : ℕ} {L : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ} {φ : ℝ → Fin n → ℝ}
    {t : ℝ} : EulerLagrange L φ t ↔ ∀ i, HasDerivAt (fun s => dV L (jet φ s) (Pi.single i 1))
      (dX L (jet φ t) (Pi.single i 1)) t := by
  have hsum : ∀ ℓ : (Fin n → ℝ) →L[ℝ] ℝ, ∑ i, ℓ (Pi.single i 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i = ℓ := fun ℓ => by
    refine ContinuousLinearMap.ext fun x => ?_
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
    simp only [sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (Pi.single i (x i) : Fin n → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [h1, map_smul, smul_eq_mul, mul_comm]
  constructor
  · intro h i
    have h1 := HasDerivAt.clm_apply h (hasDerivAt_const t (Pi.single i (1 : ℝ)))
    rw [map_zero, add_zero] at h1
    exact h1
  · intro h
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
    rw [hsum] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun s => (hsum _).symm)

/-- The derivative of `L` splits into its three partial derivatives. -/
theorem fderiv_split (L : E × E × ℝ → ℝ) (p : E × E × ℝ) (x v : E) (s : ℝ) :
    fderiv ℝ L p (x, v, s) = dX L p x + dV L p v + s * dT L p := by
  have h : (x, v, s) = ((x, 0, 0) : E × E × ℝ) + (0, v, 0) + s • (0, 0, 1) := by simp
  rw [h, map_add, map_add, map_smul]
  rfl

private theorem contDiff_jet {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (jet φ) :=
  (hφ.of_le (by norm_num)).prodMk
    (((contDiff_succ_iff_deriv (n := 1)).mp (by rwa [one_add_one_eq_two])).2.2.prodMk
      contDiff_id)

private theorem contDiffAt_momentum {L : E × E × ℝ → ℝ} {φ : ℝ → E} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (jet φ t)) (hφ : ContDiff ℝ 2 φ) :
    ContDiffAt ℝ 1 (momentum L φ) t :=
  ((hL.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const).comp t
    (contDiff_jet hφ).contDiffAt

private theorem continuousAt_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} (h : ContDiffAt ℝ 1 f t) : ContinuousAt (deriv f) t := by
  have h1 := (h.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
    (continuousAt_const (y := (1 : ℝ)))
  simpa only [fderiv_apply_one_eq_deriv] using h1

private theorem jet_add {φ ξ : ℝ → E} (hφ : ContDiff ℝ 2 φ) (hξ : ContDiff ℝ 1 ξ) (s t : ℝ) :
    jet (φ + s • ξ) t = (φ t, deriv φ t, t) + s • (ξ t, deriv ξ t, 0) := by
  have h1 : DifferentiableAt ℝ φ t := (hφ.differentiable (by norm_num)) t
  have h2 : DifferentiableAt ℝ ξ t := (hξ.differentiable (by norm_num)) t
  simp only [jet, deriv_add h1 (h2.const_smul s), deriv_const_smul s h2]
  simp

/-- **The first variation of the action** (Hamilton's principle, first half). Let `L` be of the
class `C²` on an open set `Ω` of places, velocities and times, `φ` a path of the class `C²` in it,
and `ξ` a variation of the class `C¹` that vanishes at both ends. Then `d/ds S(φ + s ξ)` at `s = 0`
is `∫ (∂L/∂x - d/dt ∂L/∂v) · ξ dt`. -/
theorem first_variation {L : E × E × ℝ → ℝ} {Ω : Set (E × E × ℝ)} (hΩ : IsOpen Ω)
    (hL : ContDiffOn ℝ 2 L Ω) {φ ξ : ℝ → E} (hφ : ContDiff ℝ 2 φ) (hξ : ContDiff ℝ 1 ξ) {a b : ℝ}
    (hφΩ : ∀ t ∈ [[a, b]], jet φ t ∈ Ω) (ha : ξ a = 0) (hb : ξ b = 0) :
    HasDerivAt (fun s : ℝ => action L a b (φ + s • ξ))
      (∫ t in a..b, (dX L (jet φ t) - deriv (momentum L φ) t) (ξ t)) 0 := by
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hξ' : Continuous (deriv ξ) := hξ.continuous_deriv le_rfl
  have hLat : ∀ p ∈ Ω, ContDiffAt ℝ 2 L p := fun p hp => hL.contDiffAt (hΩ.mem_nhds hp)
  -- the varied path stays in `Ω` for small `s`
  set P : ℝ → ℝ → E × E × ℝ := fun s t => (φ t, deriv φ t, t) + s • (ξ t, deriv ξ t, 0) with hP
  have hPc : Continuous fun q : ℝ × ℝ => P q.1 q.2 := by
    have := hφ.continuous; have := hξ.continuous
    fun_prop
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_uIcc (a := a) (b := b)) (hΩ.preimage hPc) (by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      obtain rfl : s = 0 := hs
      simpa [hP, jet] using hφΩ t ht)
  obtain ⟨ε, hε, hεu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (h0u rfl))
  have hin : ∀ s ∈ Metric.closedBall (0 : ℝ) ε, ∀ t ∈ [[a, b]], P s t ∈ Ω := fun s hs t ht =>
    @huv (s, t) ⟨hεu hs, hv ht⟩
  have h0ε : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) ε := Metric.mem_closedBall_self hε.le
  set F' : ℝ → ℝ → ℝ := fun s t => fderiv ℝ L (P s t) (ξ t, deriv ξ t, 0) with hF'
  have hF'c : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2)
      (Metric.closedBall 0 ε ×ˢ [[a, b]]) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ L (P q.1 q.2))
        (Metric.closedBall 0 ε ×ˢ [[a, b]]) := fun q hq =>
      (((hLat _ (hin q.1 hq.1 q.2 hq.2)).fderiv_right (m := 1) (by norm_num)).continuousAt.comp
        (f := fun q : ℝ × ℝ => P q.1 q.2) hPc.continuousAt).continuousWithinAt
    have := hξ.continuous
    exact h1.clm_apply (by fun_prop)
  have hFc : ContinuousOn (fun q : ℝ × ℝ => L (P q.1 q.2))
      (Metric.closedBall 0 ε ×ˢ [[a, b]]) := fun q hq =>
    ((hLat _ (hin q.1 hq.1 q.2 hq.2)).continuousAt.comp
      (f := fun q : ℝ × ℝ => P q.1 q.2) hPc.continuousAt).continuousWithinAt
  have hline : ∀ s ∈ Metric.closedBall (0 : ℝ) ε,
      MapsTo (fun t : ℝ => (s, t)) [[a, b]] (Metric.closedBall 0 ε ×ˢ [[a, b]]) :=
    fun s hs t ht => ⟨hs, ht⟩
  have hlc : ∀ s : ℝ, ContinuousOn (fun t : ℝ => (s, t)) [[a, b]] := fun s => by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) ε).prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn hF'c
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := a) (b := b) (bound := fun _ => C)
    (F := fun s t => L (P s t)) (F' := F') (x₀ := 0) (Metric.closedBall_mem_nhds 0 hε)
    (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε] with s hs
      exact ((hFc.comp (hlc s) (hline s hs)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
    (hFc.comp (hlc 0) (hline 0 h0ε)).intervalIntegrable
    (((hF'c.comp (hlc 0) (hline 0 h0ε)).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun t ht s hs => hC (s, t) ⟨hs, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht s hs => by
      have h1 : HasDerivAt (fun s : ℝ => P s t) (ξ t, deriv ξ t, (0 : ℝ)) s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const
          (ξ t, deriv ξ t, (0 : ℝ))).const_add (φ t, deriv φ t, t)
      exact ((hLat _ (hin s hs t (uIoc_subset_uIcc ht))).differentiableAt
        (by norm_num)).hasFDerivAt.comp_hasDerivAt s h1)).2
  have hact : (fun s : ℝ => action L a b (φ + s • ξ)) = fun s => ∫ t in a..b, L (P s t) := by
    funext s
    exact intervalIntegral.integral_congr fun t _ => by simp only [jet_add hφ hξ, hP]
  rw [hact]
  convert key using 1
  -- integration by parts
  have hp : ∀ t ∈ [[a, b]], ContDiffAt ℝ 1 (momentum L φ) t := fun t ht =>
    contDiffAt_momentum (hLat _ (hφΩ t ht)) hφ
  have hpd : ∀ t ∈ [[a, b]], HasDerivAt (momentum L φ) (deriv (momentum L φ) t) t := fun t ht =>
    ((hp t ht).differentiableAt (by norm_num)).hasDerivAt
  have hpc : ContinuousOn (deriv (momentum L φ)) [[a, b]] := fun t ht =>
    (continuousAt_deriv (hp t ht)).continuousWithinAt
  have hmc : ContinuousOn (momentum L φ) [[a, b]] := fun t ht =>
    (hp t ht).continuousAt.continuousWithinAt
  have hξd : ∀ t, HasDerivAt ξ (deriv ξ t) t := fun t =>
    ((hξ.differentiable (by norm_num)) t).hasDerivAt
  have h2 : IntervalIntegrable
      (fun t => deriv (momentum L φ) t (ξ t) + momentum L φ t (deriv ξ t)) volume a b :=
    ((hpc.clm_apply hξ.continuous.continuousOn).add
      (hmc.clm_apply hξ'.continuousOn)).intervalIntegrable
  have hparts : ∫ t in a..b, (deriv (momentum L φ) t (ξ t) + momentum L φ t (deriv ξ t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => momentum L φ t (ξ t)) (fun t ht => (hpd t ht).clm_apply (hξd t)) h2]
    simp [ha, hb]
  have hXc : ContinuousOn (fun t => dX L (jet φ t)) [[a, b]] := fun t ht =>
    ((((hLat _ (hφΩ t ht)).fderiv_right (m := 1) (by norm_num)).clm_comp
      contDiffAt_const).continuousAt.comp
        (contDiff_jet hφ).continuous.continuousAt).continuousWithinAt
  have h1 : IntervalIntegrable (fun t => (dX L (jet φ t) - deriv (momentum L φ) t) (ξ t))
      volume a b :=
    ((hXc.sub hpc).clm_apply hξ.continuous.continuousOn).intervalIntegrable
  have hsum : ∫ t in a..b, (dX L (jet φ t) - deriv (momentum L φ) t) (ξ t) =
      ∫ t in a..b, ((dX L (jet φ t) - deriv (momentum L φ) t) (ξ t) +
        (deriv (momentum L φ) t (ξ t) + momentum L φ t (deriv ξ t))) := by
    rw [intervalIntegral.integral_add h1 h2, hparts, add_zero]
  rw [hsum]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hF', hP, zero_smul, add_zero, fderiv_split, zero_mul, sub_apply]
  change _ = dX L (jet φ t) (ξ t) + momentum L φ t (deriv ξ t)
  ring

/-- **Hamilton's principle.** The path `φ` is a critical point of the action among the paths with
the same ends exactly when it solves the Euler–Lagrange equation on the whole interval. The step
back is the fundamental lemma of the calculus of variations. -/
theorem critical_iff {L : E × E × ℝ → ℝ} {Ω : Set (E × E × ℝ)} (hΩ : IsOpen Ω)
    (hL : ContDiffOn ℝ 2 L Ω) {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ) {a b : ℝ} (hab : a < b)
    (hφΩ : ∀ t ∈ Icc a b, jet φ t ∈ Ω) :
    (∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → ξ a = 0 → ξ b = 0 →
        HasDerivAt (fun s : ℝ => action L a b (φ + s • ξ)) 0 0) ↔
      ∀ t ∈ Icc a b, EulerLagrange L φ t := by
  have hLat : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 L (jet φ t) := fun t ht =>
    hL.contDiffAt (hΩ.mem_nhds (hφΩ t ht))
  have hp : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (momentum L φ) t := fun t ht =>
    contDiffAt_momentum (hLat t ht) hφ
  have hφΩ' : ∀ t ∈ [[a, b]], jet φ t ∈ Ω := by rwa [uIcc_of_le hab.le]
  constructor
  · intro h t ht
    have hc : ContinuousOn (fun t => dX L (jet φ t) - deriv (momentum L φ) t) (Icc a b) :=
      fun t ht => ((((hLat t ht).fderiv_right (m := 1) (by norm_num)).clm_comp
        contDiffAt_const).continuousAt.comp (contDiff_jet hφ).continuous.continuousAt
          |>.sub (continuousAt_deriv (hp t ht))).continuousWithinAt
    suffices hz : ∀ e : E, EqOn (fun t => (dX L (jet φ t) - deriv (momentum L φ) t) e)
        (fun _ => 0) (Icc a b) by
      have h0 : dX L (jet φ t) - deriv (momentum L φ) t = 0 := by
        ext e; exact hz e ht
      have := ((hp t ht).differentiableAt (by norm_num)).hasDerivAt
      rwa [← sub_eq_zero.mp h0] at this
    intro e
    have hfc : ContinuousOn (fun t => (dX L (jet φ t) - deriv (momentum L φ) t) e) (Icc a b) :=
      hc.clm_apply continuousOn_const
    have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioo a b)
      (μ := volume) (f := fun t => (dX L (jet φ t) - deriv (momentum L φ) t) e)
      ((hfc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (fun g hg _ hsupp => by
        have hout : ∀ t, t ∉ Ioo a b → g t = 0 := fun t ht =>
          image_eq_zero_of_notMem_tsupport fun h' => ht (hsupp h')
        have hg1 : ContDiff ℝ 1 fun t => g t • e :=
          (hg.of_le (by exact_mod_cast le_top)).smul contDiff_const
        have ha : g a • e = 0 := by rw [hout a (by simp), zero_smul]
        have hb : g b • e = 0 := by rw [hout b (by simp), zero_smul]
        have hd := (first_variation hΩ hL hφ hg1 hφΩ' ha hb).unique (h _ hg1 ha hb)
        rw [intervalIntegral.integral_of_le hab.le] at hd
        rw [← hd, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
          fun t ht => by
            rw [hout t fun h' => ht (Ioo_subset_Ioc_self h'), zero_smul] ]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        simp)
    have hIoo : EqOn (fun t => (dX L (jet φ t) - deriv (momentum L φ) t) e) (fun _ => 0)
        (Ioo a b) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        (hfc.mono Ioo_subset_Icc_self) continuousOn_const
      exact (ae_restrict_iff' measurableSet_Ioo).mpr hae
    exact hIoo.of_subset_closure hfc continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hab.ne).superset
  · intro h ξ hξ ha hb
    have := first_variation hΩ hL hφ hξ hφΩ' ha hb
    rwa [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [uIcc_of_le hab.le] at ht
      simp [(h t ht).deriv]), intervalIntegral.integral_zero] at this

/-! ## Conserved quantities -/

/-- A quantity whose rate of change is zero on an interval keeps its value. -/
theorem constant_of_rate_zero {f : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Icc a b, f t = f a :=
  constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt

/-- **Noether's theorem**, the infinitesimal form: if the field `X` changes `L` by nothing to the
first order, `∂L/∂x · X + ∂L/∂v · (DX v) = 0`, then the momentum in its direction, `p · X(φ)`, has
the rate of change zero along a solution. -/
theorem noether_field {L : E × E × ℝ → ℝ} {X : E → E} {φ : ℝ → E} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hX : DifferentiableAt ℝ X (φ t))
    (hsym : dX L (jet φ t) (X (φ t)) + dV L (jet φ t) (fderiv ℝ X (φ t) (deriv φ t)) = 0)
    (h : EulerLagrange L φ t) : HasDerivAt (fun s => momentum L φ s (X (φ s))) 0 t := by
  have h1 : HasDerivAt (fun s => X (φ s)) (fderiv ℝ X (φ t) (deriv φ t)) t :=
    hX.hasFDerivAt.comp_hasDerivAt t hφ.hasDerivAt
  rw [← hsym]
  exact HasDerivAt.clm_apply h h1

/-- **Noether's theorem.** Let `h_s(x) = H(s, x)` be a family of maps of the class `C²` with
`h_0 = id` that leaves the Lagrangian unchanged, `L(h_s(x), Dh_s(x) v, t) = L(x, v, t)`. Then
along every solution of the Euler–Lagrange equation the quantity `p · X(φ)`, with
`X = d h_s / ds` at `s = 0`, is conserved. -/
theorem noether {L : E × E × ℝ → ℝ} (hL : Differentiable ℝ L) {H : ℝ × E → E}
    (hH : ContDiff ℝ 2 H) (h0 : ∀ x, H (0, x) = x)
    (hinv : ∀ s x v t, L (H (s, x), fderiv ℝ (fun y => H (s, y)) x v, t) = L (x, v, t))
    {φ : ℝ → E} (hφ : Differentiable ℝ φ) {a b : ℝ} (h : ∀ t ∈ Icc a b, EulerLagrange L φ t) :
    ∀ t ∈ Icc a b, momentum L φ t (deriv (fun s => H (s, φ t)) 0)
      = momentum L φ a (deriv (fun s => H (s, φ a)) 0) := by
  have hHd := hH.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ H) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- the partial derivatives of `H`
  have hx : ∀ s x v, fderiv ℝ (fun y => H (s, y)) x v = fderiv ℝ H (s, x) (0, v) := fun s x v => by
    have h1 : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      hasFDerivAt_prodMk_right s x
    have h2 := ((hHd (s, x)).hasFDerivAt.comp x h1).fderiv
    change fderiv ℝ (H ∘ fun y : E => (s, y)) x v = _
    rw [h2]
    simp
  have hs : ∀ x s, HasDerivAt (fun s => H (s, x)) (fderiv ℝ H (s, x) (1, 0)) s := fun x s =>
    (hHd (s, x)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  set X : E → E := fun x => fderiv ℝ H (0, x) (1, 0) with hXdef
  have hX : ∀ x, HasFDerivAt X
      (((fderiv ℝ (fderiv ℝ H) (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) x :=
    fun x => by
      have h1 : HasFDerivAt (fun y : E => ((0 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
        hasFDerivAt_prodMk_right 0 x
      have h2 := ((hD (0, x)).hasFDerivAt.comp x h1).clm_apply (hasFDerivAt_const (1, (0 : E)) x)
      rw [ContinuousLinearMap.comp_zero, zero_add] at h2
      exact h2
  have hsymm : ∀ x v, fderiv ℝ X x v = fderiv ℝ (fderiv ℝ H) (0, x) (1, 0) (0, v) := fun x v => by
    rw [(hX x).fderiv]
    simpa using (hH.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, v) (1, 0)
  -- the symmetry, to the first order
  have hsym : ∀ x v t, dX L (x, v, t) (X x) + dV L (x, v, t) (fderiv ℝ X x v) = 0 :=
    fun x v t => by
      have h1 : HasDerivAt (fun s => fderiv ℝ H (s, x) (0, v))
          (fderiv ℝ (fderiv ℝ H) (0, x) (1, 0) (0, v)) 0 := by
        have h2 := (hD (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
        have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
        simpa using h3
      have h2 : HasDerivAt (fun s => (H (s, x), fderiv ℝ H (s, x) (0, v), t))
          (X x, fderiv ℝ X x v, (0 : ℝ)) 0 := by
        rw [hsymm]
        exact (hs x 0).prodMk (h1.prodMk (hasDerivAt_const 0 t))
      have hp : (H (0, x), fderiv ℝ H (0, x) (0, v), t) = (x, v, t) := by
        rw [← hx, h0]
        have : (fun y => H (0, y)) = id := funext h0
        rw [this, fderiv_id]
        rfl
      have h3 := ((hL _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
      rw [hp] at h3
      have h4 : (L ∘ fun s => (H (s, x), fderiv ℝ H (s, x) (0, v), t)) = fun _ => L (x, v, t) := by
        funext s
        simp only [Function.comp_apply, ← hx, hinv]
      rw [h4] at h3
      have h5 := h3.unique (hasDerivAt_const (0 : ℝ) (L (x, v, t)))
      rwa [fderiv_split, zero_mul, add_zero] at h5
  have hder : ∀ x, deriv (fun s => H (s, x)) 0 = X x := fun x => (hs x 0).deriv
  simp only [hder]
  exact constant_of_rate_zero (f := fun t => momentum L φ t (X (φ t))) fun t ht =>
    noether_field (hφ t) (hX _).differentiableAt (hsym _ _ _) (h t ht)

/-- **A coordinate that the Lagrangian does not contain.** If `L(x + s e, v, t) = L(x, v, t)` for
all `s`, then along every solution the momentum `p · e` is conserved. -/
theorem cyclic {L : E × E × ℝ → ℝ} (hL : Differentiable ℝ L) {e : E}
    (hcyc : ∀ x v t (s : ℝ), L (x + s • e, v, t) = L (x, v, t)) {φ : ℝ → E} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, EulerLagrange L φ t) :
    ∀ t ∈ Icc a b, momentum L φ t e = momentum L φ a e := by
  refine constant_of_rate_zero (f := fun t => momentum L φ t e) fun t ht => ?_
  have h0 : dX L (jet φ t) e = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (φ t + s • e, deriv φ t, t)) (e, (0 : E), (0 : ℝ)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (φ t)
      rw [one_smul] at this
      exact this.prodMk (hasDerivAt_const (0 : ℝ) (deriv φ t, t))
    have h2 := (hL _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 : (L ∘ fun s : ℝ => (φ t + s • e, deriv φ t, t)) = fun _ => L (jet φ t) :=
      funext fun s => hcyc _ _ _ _
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const (0 : ℝ) (L (jet φ t)))
    rw [zero_smul, add_zero, fderiv_split, map_zero, zero_mul, add_zero, add_zero] at h4
    exact h4
  have := HasDerivAt.clm_apply (h t ht) (hasDerivAt_const t e)
  rwa [h0, map_zero, add_zero] at this

/-- **The energy.** Along a solution `p · φ' - L` changes at the rate `-∂L/∂t`; so it is conserved
when `L` does not contain the time. -/
theorem energy_rate {L : E × E × ℝ → ℝ} {φ : ℝ → E} {t : ℝ}
    (hL : DifferentiableAt ℝ L (jet φ t)) (hφ : DifferentiableAt ℝ φ t)
    (hφ' : DifferentiableAt ℝ (deriv φ) t) (h : EulerLagrange L φ t) :
    HasDerivAt (fun s => momentum L φ s (deriv φ s) - L (jet φ s)) (-dT L (jet φ t)) t := by
  have h1 : HasDerivAt (jet φ) (deriv φ t, deriv (deriv φ) t, 1) t :=
    hφ.hasDerivAt.prodMk (hφ'.hasDerivAt.prodMk (hasDerivAt_id t))
  have h2 := (HasDerivAt.clm_apply h hφ'.hasDerivAt).fun_sub (hL.hasFDerivAt.comp_hasDerivAt t h1)
  refine h2.congr_deriv ?_
  rw [fderiv_split]
  change _ + dV L (jet φ t) (deriv (deriv φ) t) - _ = _
  ring

/-! ## Geodesics -/

section Geodesics

/-- The Christoffel symbols of the first kind of a metric `g` on a normed space:
`Γ(u, v; w) = (D_u g(v, w) + D_v g(u, w) - D_w g(u, v)) / 2`. -/
noncomputable def christoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v w : E) : ℝ :=
  (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) / 2

/-- The Lagrangian of a free motion in the metric `g`: half the square of the speed. -/
noncomputable def kinetic (g : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E × E × ℝ) : ℝ :=
  g p.1 p.2.1 p.2.1 / 2

private theorem kinetic_deriv {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x u v, g x u v = g x v u)
    {p : E × E × ℝ} (hg : DifferentiableAt ℝ g p.1) :
    DifferentiableAt ℝ (kinetic g) p ∧ (∀ w, dX (kinetic g) p w = fderiv ℝ g p.1 w p.2.1 p.2.1 / 2)
      ∧ dV (kinetic g) p = g p.1 p.2.1 := by
  have h1 : HasFDerivAt (fun q : E × E × ℝ => g q.1)
      ((fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ E (E × ℝ))) p :=
    hg.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : E × E × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 := ((h1.clm_apply h2).clm_apply h2).mul_const (2 : ℝ)⁻¹
  have h4 : HasFDerivAt (kinetic g) _ p := h3
  refine ⟨h4.differentiableAt, fun w => ?_, ?_⟩
  · rw [dX, h4.fderiv]
    simp
    ring
  · ext w
    rw [dV, h4.fderiv]
    simp [hs p.1 w p.2.1]
    ring

/-- **The Euler–Lagrange equation of a free motion is the equation of a geodesic**,
`g(φ'', w) + Γ(φ', φ'; w) = 0` for every `w`. The metric may have any signature. -/
theorem geodesic_iff {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x u v, g x u v = g x v u) {φ : ℝ → E}
    (hφ : ContDiff ℝ 2 φ) {t : ℝ} (hg : ∀ᶠ x in 𝓝 (φ t), DifferentiableAt ℝ g x) :
    EulerLagrange (kinetic g) φ t ↔ ∀ w, g (φ t) (deriv (deriv φ) t) w +
      christoffel g (φ t) (deriv φ t) (deriv φ t) w = 0 := by
  have hφd : HasDerivAt φ (deriv φ t) t := ((hφ.differentiable (by norm_num)) t).hasDerivAt
  have hφ' : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((((contDiff_succ_iff_deriv (n := 1)).mp (by rwa [one_add_one_eq_two])).2.2.differentiable
      (by norm_num)) t).hasDerivAt
  have hm : momentum (kinetic g) φ =ᶠ[𝓝 t] fun s => g (φ s) (deriv φ s) := by
    filter_upwards [hφ.continuous.continuousAt.eventually hg] with s hs'
    exact (kinetic_deriv hs (p := jet φ s) hs').2.2
  have hgd : HasDerivAt (fun s => g (φ s)) (fderiv ℝ g (φ t) (deriv φ t)) t :=
    HasFDerivAt.comp_hasDerivAt (l := g) (l' := fderiv ℝ g (φ t)) (f := φ) t
      hg.self_of_nhds.hasFDerivAt hφd
  have hd : HasDerivAt (fun s => g (φ s) (deriv φ s))
      (fderiv ℝ g (φ t) (deriv φ t) (deriv φ t) + g (φ t) (deriv (deriv φ) t)) t :=
    hgd.clm_apply hφ'
  have hX := (kinetic_deriv hs (p := jet φ t) hg.self_of_nhds).2.1
  have hd' := hd.congr_of_eventuallyEq hm
  have key : EulerLagrange (kinetic g) φ t ↔ dX (kinetic g) (jet φ t) =
      fderiv ℝ g (φ t) (deriv φ t) (deriv φ t) + g (φ t) (deriv (deriv φ) t) :=
    ⟨fun h => HasDerivAt.unique h hd', fun h => by rw [EulerLagrange, h]; exact hd'⟩
  rw [key, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun w => ?_
  rw [hX w, add_apply, christoffel]
  simp only [jet]
  constructor <;> intro h <;> linarith

/-- **Geodesics are the critical paths of the energy** `∫ g(φ', φ') / 2 dt`, for a metric of the
class `C²` on an open set, of any signature. -/
theorem geodesic_critical {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x u v, g x u v = g x v u)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ)
    {a b : ℝ} (hab : a < b) (hφU : ∀ t ∈ Icc a b, φ t ∈ U) :
    (∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → ξ a = 0 → ξ b = 0 →
        HasDerivAt (fun s : ℝ => action (kinetic g) a b (φ + s • ξ)) 0 0) ↔
      ∀ t ∈ Icc a b, ∀ w, g (φ t) (deriv (deriv φ) t) w +
        christoffel g (φ t) (deriv φ t) (deriv φ t) w = 0 := by
  have hΩ : IsOpen (U ×ˢ (univ : Set (E × ℝ))) := hU.prod isOpen_univ
  have hL : ContDiffOn ℝ 2 (kinetic g) (U ×ˢ (univ : Set (E × ℝ))) := by
    have h1 : ContDiffOn ℝ 2 (fun p : E × E × ℝ => g p.1) (U ×ˢ (univ : Set (E × ℝ))) :=
      hg.comp contDiff_fst.contDiffOn fun p hp => hp.1
    have h2 : ContDiffOn ℝ 2 (fun p : E × E × ℝ => p.2.1) (U ×ˢ (univ : Set (E × ℝ))) :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    exact ((h1.clm_apply h2).clm_apply h2).div_const 2
  rw [critical_iff hΩ hL hφ hab fun t ht => ⟨hφU t ht, mem_univ _⟩]
  refine forall₂_congr fun t ht => geodesic_iff hs hφ ?_
  filter_upwards [hU.mem_nhds (hφU t ht)] with x hx
  exact (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)

/-- The speed `g(φ', φ')` of a geodesic is constant: this is its energy. -/
theorem geodesic_speed {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x u v, g x u v = g x v u)
    {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ) {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g (φ t))
    (h : ∀ t ∈ Icc a b, EulerLagrange (kinetic g) φ t) :
    ∀ t ∈ Icc a b, g (φ t) (deriv φ t) (deriv φ t) = g (φ a) (deriv φ a) (deriv φ a) := by
  have hφ' : Differentiable ℝ (deriv φ) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp (by rwa [one_add_one_eq_two])).2.2.differentiable
      (by norm_num))
  have hT : ∀ t ∈ Icc a b, dT (kinetic g) (jet φ t) = 0 := fun t ht => by
    have h1 := (kinetic_deriv hs (p := jet φ t) (hg t ht)).1.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (φ t, deriv φ t, s)) ((0 : E), (0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t (φ t)).prodMk ((hasDerivAt_const t (deriv φ t)).prodMk (hasDerivAt_id t))
    have h3 : HasDerivAt (fun _ : ℝ => g (φ t) (deriv φ t) (deriv φ t) / 2)
        (dT (kinetic g) (jet φ t)) t :=
      h1.comp_hasDerivAt (f := fun s : ℝ => (φ t, deriv φ t, s)) t h2
    exact h3.unique (hasDerivAt_const t _)
  have hc := constant_of_rate_zero
    (f := fun t => momentum (kinetic g) φ t (deriv φ t) - kinetic g (jet φ t)) (a := a) (b := b)
    fun t ht => by
      have := energy_rate (kinetic_deriv hs (p := jet φ t) (hg t ht)).1
        ((hφ.differentiable (by norm_num)) t) (hφ' t) (h t ht)
      rwa [hT t ht, neg_zero] at this
  intro t ht
  have hv : ∀ t ∈ Icc a b, momentum (kinetic g) φ t (deriv φ t) - kinetic g (jet φ t) =
      g (φ t) (deriv φ t) (deriv φ t) / 2 := fun t ht => by
    rw [momentum, (kinetic_deriv hs (p := jet φ t) (hg t ht)).2.2]
    simp only [kinetic, jet]
    ring
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have := hc t ht
  simp only [hv t ht, hv a ha] at this
  linarith

end Geodesics

/-! ## From the velocities to the momenta -/

/-- The **Hamiltonian** of a Lagrangian, `H(x, p, t) = p · v - L(x, v, t)`, at the velocity
`v = W(x, p, t)` that belongs to the momentum `p`. The momentum is a covector. -/
noncomputable def legendre (L : E × E × ℝ → ℝ) (W : E × (E →L[ℝ] ℝ) × ℝ → E)
    (y : E × (E →L[ℝ] ℝ) × ℝ) : ℝ := y.2.1 (W y) - L (y.1, W y, y.2.2)

/-- **The Legendre transform is the greatest value of** `p · v - L`: for `L` convex in the velocity
and `p = ∂L/∂v` at the velocity `w`, no other velocity gives more (Young's inequality). -/
theorem legendre_greatest {f : E → ℝ} (hf : ConvexOn ℝ univ f) {w : E} (hd : DifferentiableAt ℝ f w)
    (v : E) : fderiv ℝ f w v - f v ≤ fderiv ℝ f w w - f w := by
  have h1 : ConvexOn ℝ univ (fun s : ℝ => f (w + s • (v - w))) := by
    have := hf.comp_affineMap (AffineMap.lineMap w v : ℝ →ᵃ[ℝ] E)
    rw [preimage_univ] at this
    convert this using 2 with s
    simp [AffineMap.lineMap_apply, add_comm]
  have h2 : HasDerivAt (fun s : ℝ => f (w + s • (v - w))) (fderiv ℝ f w (v - w)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => w + s • (v - w)) (v - w) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v - w)).const_add w
    have h4 : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • (v - w)) := by
      simpa using hd.hasFDerivAt
    exact h4.comp_hasDerivAt (0 : ℝ) h3
  have h5 := h1.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) one_pos h2
  simp only [slope_def_field, one_smul, zero_smul, add_zero, sub_zero, div_one, add_sub_cancel,
    map_sub] at h5
  linarith

/-- The derivative of the Hamiltonian: the velocity drops out, because `p = ∂L/∂v` there. -/
theorem fderiv_legendre {L : E × E × ℝ → ℝ} {W : E × (E →L[ℝ] ℝ) × ℝ → E}
    {y : E × (E →L[ℝ] ℝ) × ℝ} (hL : DifferentiableAt ℝ L (y.1, W y, y.2.2))
    (hW : DifferentiableAt ℝ W y) (hp : dV L (y.1, W y, y.2.2) = y.2.1)
    (x : E) (ρ : E →L[ℝ] ℝ) (s : ℝ) :
    fderiv ℝ (legendre L W) y (x, ρ, s) =
      ρ (W y) - dX L (y.1, W y, y.2.2) x - s * dT L (y.1, W y, y.2.2) := by
  have h1 : HasFDerivAt (fun z : E × (E →L[ℝ] ℝ) × ℝ => z.2.1)
      ((ContinuousLinearMap.fst ℝ (E →L[ℝ] ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ E ((E →L[ℝ] ℝ) × ℝ))) y := hasFDerivAt_fst.comp y hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : E × (E →L[ℝ] ℝ) × ℝ => z.2.2)
      ((ContinuousLinearMap.snd ℝ (E →L[ℝ] ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ E ((E →L[ℝ] ℝ) × ℝ))) y := hasFDerivAt_snd.comp y hasFDerivAt_snd
  have h3 := hL.hasFDerivAt.comp (f := fun z : E × (E →L[ℝ] ℝ) × ℝ => (z.1, W z, z.2.2)) y
    (hasFDerivAt_fst.prodMk (hW.hasFDerivAt.prodMk h2))
  have h4 : HasFDerivAt (legendre L W) _ y := (h1.clm_apply hW.hasFDerivAt).sub h3
  rw [h4.fderiv]
  simp [fderiv_split, hp]
  ring

/-- **From Lagrange to Hamilton.** Let `W(x, p, t)` be the velocity that belongs to the momentum
`p`, a differentiable function, and `H = p · W - L`. Along every path `∂H/∂p = φ'`, and the path
solves the Euler–Lagrange equation of `L` exactly when its momentum solves `p' = -∂H/∂x`.
Moreover `∂H/∂t = -∂L/∂t`. -/
theorem legendre_hamilton {L : E × E × ℝ → ℝ} {W : E × (E →L[ℝ] ℝ) × ℝ → E} {φ : ℝ → E} {t : ℝ}
    (hL : DifferentiableAt ℝ L (jet φ t)) (hW : DifferentiableAt ℝ W (φ t, momentum L φ t, t))
    (hWφ : W (φ t, momentum L φ t, t) = deriv φ t) :
    (∀ ρ : E →L[ℝ] ℝ,
      fderiv ℝ (legendre L W) (φ t, momentum L φ t, t) (0, ρ, 0) = ρ (deriv φ t)) ∧
    (EulerLagrange L φ t ↔ HasDerivAt (momentum L φ)
      (-(fderiv ℝ (legendre L W) (φ t, momentum L φ t, t)).comp
        (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ))) t) ∧
    fderiv ℝ (legendre L W) (φ t, momentum L φ t, t) (0, 0, 1) = -dT L (jet φ t) := by
  have hj : ((φ t, W (φ t, momentum L φ t, t), t) : E × E × ℝ) = jet φ t := by rw [hWφ]; rfl
  have key := fun x ρ s => fderiv_legendre (L := L) (W := W) (y := (φ t, momentum L φ t, t))
    (by simpa only [hj] using hL) hW (by simp only [hj]; rfl) x ρ s
  simp only [hWφ] at key
  refine ⟨fun ρ => by simp [key], ?_, by simp [key, jet]⟩
  have hX : -(fderiv ℝ (legendre L W) (φ t, momentum L φ t, t)).comp
      (ContinuousLinearMap.inl ℝ E ((E →L[ℝ] ℝ) × ℝ)) = dX L (jet φ t) := by
    ext x
    have h := key x 0 0
    simp only [zero_apply, zero_sub, zero_mul, sub_zero] at h
    change -fderiv ℝ (legendre L W) (φ t, momentum L φ t, t) (x, 0, 0) = _
    rw [h, neg_neg]
    rfl
  rw [hX]
  rfl


/-! ## Hamilton's equations -/

section Hamilton
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Lagrangian `p · q' - H(q, p)` on the phase space. -/
noncomputable def phaseL (H : V × V → ℝ) (x : (V × V) × (V × V) × ℝ) : ℝ :=
  ⟪x.1.2, x.2.1.1⟫_ℝ - H x.1

/-- **Hamilton's equations are the Euler–Lagrange equations of** `∫ (p · q' - H) dt` in the phase
space: `q' = ∂H/∂p` and `p' = -∂H/∂q`, written with every test vector `w`. -/
theorem hamilton_iff {H : V × V → ℝ} (hH : Differentiable ℝ H) {φ : ℝ → V × V} {t : ℝ}
    (hφ : Differentiable ℝ φ) :
    EulerLagrange (phaseL H) φ t ↔ ∀ w, ⟪w, (deriv φ t).1⟫_ℝ = fderiv ℝ H (φ t) (0, w) ∧
      ⟪(deriv φ t).2, w⟫_ℝ = -fderiv ℝ H (φ t) (w, 0) := by
  have hL : ∀ x : (V × V) × (V × V) × ℝ, ∀ u v : V × V,
      dX (phaseL H) x u = ⟪u.2, x.2.1.1⟫_ℝ - fderiv ℝ H x.1 u ∧
        dV (phaseL H) x v = ⟪x.1.2, v.1⟫_ℝ := fun x u v => by
    have h1 : HasFDerivAt (fun y : (V × V) × (V × V) × ℝ => y.1.2)
        ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.fst ℝ (V × V) ((V × V) × ℝ)))
        x := hasFDerivAt_snd.comp x hasFDerivAt_fst
    have h2 : HasFDerivAt (fun y : (V × V) × (V × V) × ℝ => y.2.1.1)
        ((ContinuousLinearMap.fst ℝ V V).comp ((ContinuousLinearMap.fst ℝ (V × V) ℝ).comp
          (ContinuousLinearMap.snd ℝ (V × V) ((V × V) × ℝ)))) x :=
      hasFDerivAt_fst.comp x (hasFDerivAt_fst.comp x hasFDerivAt_snd)
    have h3 : HasFDerivAt (phaseL H) _ x :=
      (h1.inner ℝ h2).sub ((hH x.1).hasFDerivAt.comp x hasFDerivAt_fst)
    constructor
    · rw [dX, h3.fderiv]
      simp
    · rw [dV, h3.fderiv]
      simp
  have hm : momentum (phaseL H) φ =
      fun s => (innerSL ℝ (φ s).2).comp (ContinuousLinearMap.fst ℝ V V) := by
    funext s
    refine ContinuousLinearMap.ext fun v => ?_
    rw [momentum, (hL (jet φ s) 0 v).2]
    simp [jet]
  have hp : HasDerivAt (fun s => (φ s).2) (deriv φ t).2 t :=
    (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t (hφ t).hasDerivAt
  have hd : HasDerivAt (momentum (phaseL H) φ)
      ((innerSL ℝ (deriv φ t).2).comp (ContinuousLinearMap.fst ℝ V V)) t := by
    rw [hm]
    have h1 : HasDerivAt (fun s => innerSL ℝ (φ s).2) (innerSL ℝ (deriv φ t).2) t :=
      (innerSL ℝ (E := V)).hasFDerivAt.comp_hasDerivAt t hp
    simpa using h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.fst ℝ V V))
  have key : EulerLagrange (phaseL H) φ t ↔ dX (phaseL H) (jet φ t) =
      (innerSL ℝ (deriv φ t).2).comp (ContinuousLinearMap.fst ℝ V V) :=
    ⟨fun h => h.unique hd, fun h => by rw [EulerLagrange, h]; exact hd⟩
  rw [key, ContinuousLinearMap.ext_iff]
  have hX : ∀ u, dX (phaseL H) (jet φ t) u =
      ⟪u.2, (deriv φ t).1⟫_ℝ - fderiv ℝ H (φ t) u := fun u => (hL (jet φ t) u 0).1
  simp only [hX, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply]
  constructor
  · intro h w
    have h1 := h (0, w)
    have h2 := h (w, 0)
    simp only [inner_zero_right, inner_zero_left] at h1 h2
    constructor <;> linarith
  · rintro h ⟨w₁, w₂⟩
    have h1 : ((w₁, w₂) : V × V) = (w₁, 0) + (0, w₂) := by simp
    rw [h1, map_add]
    simp only [Prod.fst_add, Prod.snd_add, zero_add, add_zero, (h w₂).1, (h w₁).2]
    ring

/-- **Newton's equation** is the Euler–Lagrange equation of `L = m ‖v‖² / 2 - W(x)`:
`m φ'' = -∇W(φ)`, written with every test vector `w`. -/
theorem newton_iff {m : ℝ} {W : V → ℝ} (hW : Differentiable ℝ W) {φ : ℝ → V}
    (hφ : ContDiff ℝ 2 φ) {t : ℝ} :
    EulerLagrange (fun x => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) φ t ↔
      ∀ w, m * ⟪deriv (deriv φ) t, w⟫_ℝ = -fderiv ℝ W (φ t) w := by
  have hL : ∀ x : V × V × ℝ, ∀ w : V,
      dX (fun x : V × V × ℝ => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) x w = -fderiv ℝ W x.1 w ∧
        dV (fun x : V × V × ℝ => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) x w = m * ⟪x.2.1, w⟫_ℝ :=
    fun x w => by
    have h2 : HasFDerivAt (fun y : V × V × ℝ => y.2.1)
        ((ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ V (V × ℝ))) x :=
      hasFDerivAt_fst.comp x hasFDerivAt_snd
    have h3 : HasFDerivAt (fun x : V × V × ℝ => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) _ x :=
      (h2.norm_sq.const_mul (m / 2)).sub ((hW x.1).hasFDerivAt.comp x hasFDerivAt_fst)
    constructor
    · rw [dX, h3.fderiv]
      simp
    · rw [dV, h3.fderiv]
      simp
      ring
  have hφ' : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((((contDiff_succ_iff_deriv (n := 1)).mp (by rwa [one_add_one_eq_two])).2.2.differentiable
      (by norm_num)) t).hasDerivAt
  have hm : momentum (fun x : V × V × ℝ => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) φ =
      fun s => m • innerSL ℝ (deriv φ s) := by
    funext s
    refine ContinuousLinearMap.ext fun v => ?_
    rw [momentum, (hL (jet φ s) v).2]
    simp [jet]
  have hd : HasDerivAt (momentum (fun x : V × V × ℝ => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) φ)
      (m • innerSL ℝ (deriv (deriv φ) t)) t := by
    rw [hm]
    exact ((innerSL ℝ (E := V)).hasFDerivAt.comp_hasDerivAt t hφ').const_smul m
  have key : EulerLagrange (fun x => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) φ t ↔
      dX (fun x : V × V × ℝ => m / 2 * ‖x.2.1‖ ^ 2 - W x.1) (jet φ t) =
        m • innerSL ℝ (deriv (deriv φ) t) :=
    ⟨fun h => HasDerivAt.unique h hd, fun h => by rw [EulerLagrange, h]; exact hd⟩
  rw [key, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun w => ?_
  rw [(hL (jet φ t) w).1]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, jet]
  exact eq_comm

/-- **Newton's equation in one coordinate**: `m φ'' = -W'(φ)`. -/
theorem newton_line {m : ℝ} {W : ℝ → ℝ} (hW : Differentiable ℝ W) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {t : ℝ} : EulerLagrange (fun x : ℝ × ℝ × ℝ => m / 2 * x.2.1 ^ 2 - W x.1) φ t ↔
      m * deriv (deriv φ) t = -deriv W (φ t) := by
  have h := newton_iff (m := m) hW hφ (t := t)
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hd : ∀ w, fderiv ℝ W (φ t) w = w * deriv W (φ t) := fun w => by
    rw [← smul_eq_mul, ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply]
  rw [h]
  simp only [hd, RCLike.inner_apply, conj_trivial]
  constructor
  · intro h1
    simpa using h1 1
  · intro h1 w
    linear_combination w * h1

/-- **The pendulum** of the length `l` and the mass `m`: for `L = m l² θ'² / 2 + m g l cos θ` the
Euler–Lagrange equation is `θ'' = -(g / l) sin θ`. -/
theorem pendulum {m g l : ℝ} (hm : m ≠ 0) (hl : l ≠ 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) {t : ℝ} :
    EulerLagrange (fun x : ℝ × ℝ × ℝ =>
        m * l ^ 2 / 2 * x.2.1 ^ 2 - -(m * g * l * Real.cos x.1)) θ t ↔
      deriv (deriv θ) t = -(g / l) * Real.sin (θ t) := by
  have hW : ∀ x, HasDerivAt (fun x => -(m * g * l * Real.cos x)) (m * g * l * Real.sin x) x :=
    fun x => by simpa using ((Real.hasDerivAt_cos x).const_mul (m * g * l)).fun_neg
  rw [newton_line (m := m * l ^ 2) (fun x => (hW x).differentiableAt) hθ, (hW _).deriv]
  constructor
  · intro h
    field_simp
    apply mul_left_cancel₀ (mul_ne_zero hm hl)
    linear_combination h
  · intro h
    rw [h]
    field_simp

/-- **Noether's theorem in Hamiltonian form.** Let `τ_s = e^{sA}` act on the places and `e^{-sA*}`
on the momenta, and let `H` be unchanged. Then the bracket of `H` with `Q(q, p) = ⟪p, A q⟫`, the
derivative of `H` in the direction `(∂Q/∂p, -∂Q/∂q) = (A q, -A* p)`, is zero, and `Q` is conserved
along every solution of Hamilton's equations. -/
theorem noether_hamiltonian [CompleteSpace V] {H : V × V → ℝ} (hH : Differentiable ℝ H)
    (A : V →L[ℝ] V)
    (hinv : ∀ (s : ℝ) (q p : V), H (NormedSpace.exp (s • A) q,
      NormedSpace.exp (s • -ContinuousLinearMap.adjoint A) p) = H (q, p)) :
    (∀ x : V × V, fderiv ℝ H x (A x.1, -ContinuousLinearMap.adjoint A x.2) = 0) ∧
      ∀ (φ : ℝ → V × V) (a b : ℝ), Differentiable ℝ φ →
        (∀ t ∈ Icc a b, EulerLagrange (phaseL H) φ t) →
          ∀ t ∈ Icc a b, ⟪(φ t).2, A (φ t).1⟫_ℝ = ⟪(φ a).2, A (φ a).1⟫_ℝ := by
  have hexp : ∀ (B : V →L[ℝ] V) (v : V),
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B) v) (B v) 0 := fun B v => by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)).clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using h1
  have hbr : ∀ x : V × V, fderiv ℝ H x (A x.1, -ContinuousLinearMap.adjoint A x.2) = 0 :=
    fun x => by
    have h1 := (hexp A x.1).prodMk (hexp (-ContinuousLinearMap.adjoint A) x.2)
    have h2 : HasFDerivAt H (fderiv ℝ H x) ((fun s : ℝ => (NormedSpace.exp (s • A) x.1,
        NormedSpace.exp (s • -ContinuousLinearMap.adjoint A) x.2)) 0) := by
      simpa using (hH x).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : (H ∘ fun s : ℝ => (NormedSpace.exp (s • A) x.1,
        NormedSpace.exp (s • -ContinuousLinearMap.adjoint A) x.2)) = fun _ => H x :=
      funext fun s => hinv s x.1 x.2
    rw [h4] at h3
    simpa using h3.unique (hasDerivAt_const (0 : ℝ) (H x))
  refine ⟨hbr, fun φ a b hφ h => ?_⟩
  refine constant_of_rate_zero (f := fun t => ⟪(φ t).2, A (φ t).1⟫_ℝ) fun t ht => ?_
  have hE := (hamilton_iff hH hφ).mp (h t ht)
  have hq : HasDerivAt (fun s => (φ s).1) (deriv φ t).1 t :=
    (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (hφ t).hasDerivAt
  have hp : HasDerivAt (fun s => (φ s).2) (deriv φ t).2 t :=
    (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t (hφ t).hasDerivAt
  refine (hp.inner ℝ (A.hasFDerivAt.comp_hasDerivAt t hq)).congr_deriv ?_
  have h1 := (hE (A (φ t).1)).2
  have h2 := (hE (ContinuousLinearMap.adjoint A (φ t).2)).1
  have h3 := hbr (φ t)
  have h4 : ((A (φ t).1, -ContinuousLinearMap.adjoint A (φ t).2) : V × V) =
      (A (φ t).1, 0) - (0, ContinuousLinearMap.adjoint A (φ t).2) := by simp
  rw [h4, map_sub] at h3
  rw [ContinuousLinearMap.adjoint_inner_left] at h2
  simp only [Function.comp_apply]
  rw [h1, h2]
  linarith

end Hamilton

/-! ## Momentum on a circle -/

/-- **On a circle the momentum is an integer.** The equation `-iħ f' = p f` has a solution on the
circle, a function `f ≠ 0` with the period `2π`, exactly when `p = n ħ` with an integer `n`. -/
theorem momentum_on_circle {ħ p : ℝ} (hħ : ħ ≠ 0) :
    (∃ f : ℝ → ℂ, f ≠ 0 ∧ (∀ x, f (x + 2 * Real.pi) = f x) ∧
        ∀ x, HasDerivAt f (Complex.I * (p / ħ) * f x) x) ↔ ∃ n : ℤ, p = n * ħ := by
  have hcirc : ∀ k : ℂ, ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (k * x))
      (k * Complex.exp (k * x)) x := fun k x => by
    have h1 : HasDerivAt (fun x : ℝ => k * (x : ℂ)) k x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul k
    simpa [mul_comm] using h1.cexp
  constructor
  · rintro ⟨f, hf0, hper, hf⟩
    set k : ℂ := Complex.I * (p / ħ) with hk
    have hconst : ∀ x, f x = f 0 * Complex.exp (k * x) := fun x => by
      have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => f x * Complex.exp (-k * x)) 0 x := fun x => by
        have := (hf x).mul (hcirc (-k) x)
        convert this using 1
        ring
      have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
        (fun x => (h1 x).deriv) x 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h2
      rw [← h2, mul_assoc, ← Complex.exp_add]
      simp
    have h0 : f 0 ≠ 0 := fun h => hf0 (funext fun x => by rw [hconst x, h, zero_mul]; rfl)
    have h1 := hper 0
    rw [zero_add, hconst (2 * Real.pi)] at h1
    have h2 : Complex.exp (k * (2 * Real.pi : ℝ)) = 1 :=
      mul_left_cancel₀ h0 (by rw [h1, mul_one])
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h3 : ((p / ħ : ℝ) : ℂ) = n := by
      apply mul_right_cancel₀ hpi
      rw [← hn, hk]
      push_cast
      ring
    have h4 : p / ħ = n := by exact_mod_cast h3
    field_simp at h4
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨fun x => Complex.exp (Complex.I * n * x), fun h => ?_, fun x => ?_, fun x => ?_⟩
    · have := congrFun h 0
      simp at this
    · have : Complex.I * n * ((x + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * n * x + n * (2 * Real.pi * Complex.I) := by push_cast; ring
      beta_reduce
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · have hn : Complex.I * (((n * ħ : ℝ) : ℂ) / ħ) = Complex.I * n := by
        have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
        push_cast
        field_simp
      rw [hn]
      exact hcirc _ x

end Variations
