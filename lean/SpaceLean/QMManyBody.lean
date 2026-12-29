import Mathlib
import SpaceLean.QMPerturbation

/-!
# Many-particle systems: clusters, thresholds and the HVZ theorem (lesson `qm_many_body_hvz`)

The lesson is a guide to book chapter 13 of Gustafson & Sigal. Its theorems are about unbounded
operators on `L²(ℝ^{3n})`, which Mathlib does not have; Lean follows the lesson wherever a step is
a statement of geometry of the mass-weighted space, of counting, of explicit functions, or of
operators in finite dimension.

* **The mass-weighted geometry (§3, §6.A).** The two-body identity for momenta and for second
  derivatives (`two_body_kinetic`, `two_body_laplacian`); for `n` bodies in any real inner
  product space the splitting `∑ mᵢ|xᵢ|² = M|X|² + ∑ mᵢ|xᵢ - X|²` (`cm_decomposition`), the
  orthogonality of internal and centre-of-mass motion (`cm_orthogonal`), the centre of mass as
  the nearest point (`cm_nearest`), the internal norm through the distances of pairs
  (`internal_norm_pairs`), the same splitting cluster by cluster (`cluster_form`), and Jacobi
  coordinates of three bodies (`jacobi_three`).
* **Break-ups (§4).** Bell numbers (`bell_small`, `bell_ten`), the five partitions of three
  particles counted as Mathlib's `Finpartition`s (`finpartition_three`), `2ⁿ - 1` break-ups into
  two clusters (`two_cluster_count`, `stirling_two`), `V = V_a + I_a` (`cluster_split`) and the
  invariance of `V_a` under rigid shifts of the clusters (`cluster_translation`).
* **The HVZ theorem (§5, §6).** Only the algebraic steps: the estimate of the Weyl sequence
  (`weyl_shift`), the sum of the localized lower bounds (`localization_lower_bound`), the double
  commutator in one dimension (`double_commutator_one_dim`), the decay of the gradient of a
  homogeneous function (`homogeneous_gradient`), the cover of infinity by the regions where two
  particles are far apart (`far_pair`), the three collision lines (`collision_angle`,
  `collision_angle_equal`, `collision_angles_sum`), the staircase of continua (`staircase_union`)
  and the numbers of helium (`helium_staircase`, `helium_ionization`).
* **Decay, counting, scattering (§7–§9).** The conjugation with a general weight
  (`conjugation_general_weight`), the limit rate (`agmon_rate_iff`,
  `decay_integral_diverges`), the scaling of the three integrals under dilation
  (`dilation_scaling`), infinitely many negative trial energies (`dyadic_negative`), the border
  `|x|⁻²` (`hardy_critical`, `inverse_square_oscillation`), a trial state below `c` forces an
  eigenvalue below `c` (`trial_state_eigenvalue`), the intertwining property of a wave operator
  (`wave_operator_intertwines`) and the border `μ = 1` (`cook_integrability`).

Not here, because Mathlib has neither unbounded self-adjoint operators nor the essential
spectrum: Kato's theorem, the HVZ theorem itself, the theorem on exponential decay, Zhislin's
theorem, asymptotic completeness.
-/

namespace QMManyBody

open Real Finset
open scoped RealInnerProductSpace BigOperators

/-! ## §2: the operator -/

/-- §2.B. The split of the Coulomb potential: `1/r = e^{-r}/r + (1 - e^{-r})/r` for `r ≠ 0`. -/
theorem coulomb_split (r : ℝ) (hr : r ≠ 0) : 1 / r = exp (-r) / r + (1 - exp (-r)) / r := by
  field_simp
  ring

/-- §2.B. The tail `(1 - e^{-r})/r` is bounded: it lies between `0` and `1` for `r > 0`. -/
theorem coulomb_tail_bounded (r : ℝ) (hr : 0 < r) :
    0 ≤ (1 - exp (-r)) / r ∧ (1 - exp (-r)) / r ≤ 1 := by
  have h1 : exp (-r) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 : -r + 1 ≤ exp (-r) := add_one_le_exp (-r)
  refine ⟨div_nonneg (by linarith) hr.le, ?_⟩
  rw [div_le_one hr]
  linarith

/-- §2.B. The singular part `e^{-r}/r` is square-integrable in three dimensions: the radial
integral `∫₀^∞ (e^{-r}/r)² r² dr` equals `1/2` (so the `L²` norm squared is `4π · 1/2 = 2π`). -/
theorem coulomb_singular_square_integrable :
    ∫ r in Set.Ioi (0 : ℝ), (exp (-r) / r) ^ 2 * r ^ 2 = 1 / 2 := by
  have h := QMPerturbation.exp_moment 0 2 (by norm_num)
  have e : ∫ r in Set.Ioi (0 : ℝ), (exp (-r) / r) ^ 2 * r ^ 2
      = ∫ t in Set.Ioi (0 : ℝ), t ^ 0 * exp (-(2 * t)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have : exp (-(2 * r)) = exp (-r) ^ 2 := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    simp only [pow_zero, one_mul, this]
    field_simp
  rw [e, h]
  norm_num

/-- §2.C, obstacle 2. A sum of pair potentials of differences does not change when all particles
are shifted by the same vector. -/
theorem potential_translation_invariant {ι G : Type*} [Fintype ι] [AddCommGroup G]
    (V : ι → ι → G → ℝ) (x : ι → G) (h : G) :
    ∑ i, ∑ j, V i j ((x i + h) - (x j + h)) = ∑ i, ∑ j, V i j (x i - x j) := by
  simp

/-- §2.C, obstacle 3, on a line. Along the collision line `x₁ = x₂ = 0`, `x₃ = s → ∞`, the
potential `V₁₂(x₁ - x₂) + V₁₃(x₁ - x₃) + V₂₃(x₂ - x₃)` tends to `V₁₂(0)`, if `V₁₃` and `V₂₃`
vanish at infinity. -/
theorem valley_limit (V12 V13 V23 : ℝ → ℝ) (h13 : Filter.Tendsto V13 Filter.atBot (nhds 0))
    (h23 : Filter.Tendsto V23 Filter.atBot (nhds 0)) :
    Filter.Tendsto (fun s : ℝ => V12 (0 - 0) + V13 (0 - s) + V23 (0 - s)) Filter.atTop
      (nhds (V12 0)) := by
  have a := h13.comp Filter.tendsto_neg_atTop_atBot
  have b := h23.comp Filter.tendsto_neg_atTop_atBot
  have c := (tendsto_const_nhds (x := V12 0) (f := Filter.atTop (α := ℝ))).add (a.add b)
  simpa [Function.comp_def, add_assoc] using c

/-! ## §3.A: two bodies -/

section TwoBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- §3.A. The kinetic energy of two bodies splits: with the total momentum `P = p₁ + p₂`, the
relative momentum `p = (m₂ p₁ - m₁ p₂)/M`, `M = m₁ + m₂` and `μ = m₁ m₂/M`,
`|p₁|²/(2m₁) + |p₂|²/(2m₂) = |P|²/(2M) + |p|²/(2μ)`. -/
theorem two_body_kinetic (m1 m2 : ℝ) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (hM : m1 + m2 ≠ 0)
    (p1 p2 : E) :
    ‖p1‖ ^ 2 / (2 * m1) + ‖p2‖ ^ 2 / (2 * m2)
      = ‖p1 + p2‖ ^ 2 / (2 * (m1 + m2))
        + ‖(m2 / (m1 + m2)) • p1 - (m1 / (m1 + m2)) • p2‖ ^ 2
          / (2 * (m1 * m2 / (m1 + m2))) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm p1 p2]
  field_simp
  ring

/-- §3.A. The mass-weighted form of two bodies in the new variables: with `y = x₁ - x₂` and the
centre of mass `z`, `m₁|x₁|² + m₂|x₂|² = μ|y|² + M|z|²`. -/
theorem two_body_form (m1 m2 : ℝ) (hM : m1 + m2 ≠ 0) (x1 x2 : E) :
    m1 * ‖x1‖ ^ 2 + m2 * ‖x2‖ ^ 2
      = m1 * m2 / (m1 + m2) * ‖x1 - x2‖ ^ 2
        + (m1 + m2) * ‖(m1 / (m1 + m2)) • x1 + (m2 / (m1 + m2)) • x2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x1 x2]
  field_simp
  ring

/-- §3.A. The change of variables is invertible: `x₁ = z + (m₂/M) y`, `x₂ = z - (m₁/M) y`. -/
theorem two_body_inverse (m1 m2 : ℝ) (hM : m1 + m2 ≠ 0) (x1 x2 : E) :
    ((m1 / (m1 + m2)) • x1 + (m2 / (m1 + m2)) • x2) + (m2 / (m1 + m2)) • (x1 - x2) = x1
      ∧ ((m1 / (m1 + m2)) • x1 + (m2 / (m1 + m2)) • x2) - (m1 / (m1 + m2)) • (x1 - x2) = x2 := by
  have e : m1 / (m1 + m2) + m2 / (m1 + m2) = 1 := by field_simp
  constructor
  · have : ((m1 / (m1 + m2)) • x1 + (m2 / (m1 + m2)) • x2) + (m2 / (m1 + m2)) • (x1 - x2)
        = (m1 / (m1 + m2) + m2 / (m1 + m2)) • x1 := by
      simp only [smul_sub, add_smul]
      abel
    rw [this, e, one_smul]
  · have : ((m1 / (m1 + m2)) • x1 + (m2 / (m1 + m2)) • x2) - (m1 / (m1 + m2)) • (x1 - x2)
        = (m1 / (m1 + m2) + m2 / (m1 + m2)) • x2 := by
      simp only [smul_sub, add_smul]
      abel
    rw [this, e, one_smul]

end TwoBody

/-- §3.A. The same splitting for second derivatives, on a product `g(y) h(z)` with
`y = x₁ - x₂`, `z = (m₁x₁ + m₂x₂)/M`: the two second partial derivatives are
`g''h + 2(m₁/M) g'h' + (m₁/M)² g h''` and `g''h - 2(m₂/M) g'h' + (m₂/M)² g h''`, and
`∂₁²/m₁ + ∂₂²/m₂ = g''h/μ + g h''/M`: the mixed terms cancel. -/
theorem two_body_laplacian (m1 m2 : ℝ) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (hM : m1 + m2 ≠ 0)
    (g g' h h' : ℝ → ℝ) (g'' h'' x1 x2 : ℝ)
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' g'' (x1 - x2))
    (hh : ∀ z, HasDerivAt h (h' z) z)
    (hh' : HasDerivAt h' h'' ((m1 * x1 + m2 * x2) / (m1 + m2))) :
    let Z : ℝ → ℝ → ℝ := fun a b => (m1 * a + m2 * b) / (m1 + m2)
    let c1 := m1 / (m1 + m2)
    let c2 := m2 / (m1 + m2)
    let D11 := g'' * h (Z x1 x2) + 2 * c1 * g' (x1 - x2) * h' (Z x1 x2)
      + c1 ^ 2 * g (x1 - x2) * h''
    let D22 := g'' * h (Z x1 x2) - 2 * c2 * g' (x1 - x2) * h' (Z x1 x2)
      + c2 ^ 2 * g (x1 - x2) * h''
    (∀ a, HasDerivAt (fun a => g (a - x2) * h (Z a x2))
        (g' (a - x2) * h (Z a x2) + c1 * (g (a - x2) * h' (Z a x2))) a)
      ∧ HasDerivAt (fun a => g' (a - x2) * h (Z a x2) + c1 * (g (a - x2) * h' (Z a x2))) D11 x1
      ∧ (∀ b, HasDerivAt (fun b => g (x1 - b) * h (Z x1 b))
        (-(g' (x1 - b) * h (Z x1 b)) + c2 * (g (x1 - b) * h' (Z x1 b))) b)
      ∧ HasDerivAt (fun b => -(g' (x1 - b) * h (Z x1 b)) + c2 * (g (x1 - b) * h' (Z x1 b)))
        D22 x2
      ∧ D11 / m1 + D22 / m2
        = g'' * h (Z x1 x2) / (m1 * m2 / (m1 + m2)) + g (x1 - x2) * h'' / (m1 + m2) := by
  intro Z c1 c2 D11 D22
  have hy1 : ∀ a, HasDerivAt (fun a : ℝ => a - x2) 1 a := fun a => (hasDerivAt_id a).sub_const x2
  have hy2 : ∀ b, HasDerivAt (fun b : ℝ => x1 - b) (-1) b := fun b =>
    (hasDerivAt_id b).const_sub x1
  have hz1 : ∀ a, HasDerivAt (fun a : ℝ => Z a x2) c1 a := by
    intro a
    have := (((hasDerivAt_id a).const_mul m1).add_const (m2 * x2)).div_const (m1 + m2)
    simpa [Z, c1] using this
  have hz2 : ∀ b, HasDerivAt (fun b : ℝ => Z x1 b) c2 b := by
    intro b
    have := (((hasDerivAt_id b).const_mul m2).const_add (m1 * x1)).div_const (m1 + m2)
    simpa [Z, c2] using this
  have G1 : ∀ a, HasDerivAt (fun a => g (a - x2)) (g' (a - x2)) a := by
    intro a
    have := (hg (a - x2)).comp a (hy1 a)
    simpa [Function.comp_def] using this
  have H1 : ∀ a, HasDerivAt (fun a => h (Z a x2)) (c1 * h' (Z a x2)) a := by
    intro a
    have := (hh (Z a x2)).comp a (hz1 a)
    simpa [Function.comp_def, mul_comm] using this
  have G2 : ∀ b, HasDerivAt (fun b => g (x1 - b)) (-g' (x1 - b)) b := by
    intro b
    have := (hg (x1 - b)).comp b (hy2 b)
    simpa [Function.comp_def] using this
  have H2 : ∀ b, HasDerivAt (fun b => h (Z x1 b)) (c2 * h' (Z x1 b)) b := by
    intro b
    have := (hh (Z x1 b)).comp b (hz2 b)
    simpa [Function.comp_def, mul_comm] using this
  have G1' : HasDerivAt (fun a => g' (a - x2)) g'' x1 := by
    have := hg'.comp x1 (hy1 x1)
    simpa [Function.comp_def] using this
  have H1' : HasDerivAt (fun a => h' (Z a x2)) (c1 * h'') x1 := by
    have := (show HasDerivAt h' h'' (Z x1 x2) from hh').comp x1 (hz1 x1)
    simpa [Function.comp_def, mul_comm] using this
  have G2' : HasDerivAt (fun b => g' (x1 - b)) (-g'') x2 := by
    have := hg'.comp x2 (hy2 x2)
    simpa [Function.comp_def] using this
  have H2' : HasDerivAt (fun b => h' (Z x1 b)) (c2 * h'') x2 := by
    have := (show HasDerivAt h' h'' (Z x1 x2) from hh').comp x2 (hz2 x2)
    simpa [Function.comp_def, mul_comm] using this
  refine ⟨fun a => ?_, ?_, fun b => ?_, ?_, ?_⟩
  · have := (G1 a).mul (H1 a)
    convert this using 1
    ring
  · have := (G1'.mul (H1 x1)).add (((G1 x1).mul H1').const_mul c1)
    convert this using 1
    simp only [D11]
    ring
  · have := (G2 b).mul (H2 b)
    convert this using 1
    ring
  · have := ((G2'.mul (H2 x2)).neg).add (((G2 x2).mul H2').const_mul c2)
    convert this using 1
    simp only [D22]
    ring
  · simp only [D11, D22, c1, c2]
    field_simp
    ring

/-- §3.A. The reduced mass: `1/μ = 1/m₁ + 1/m₂`, `μ` is smaller than both masses, and for equal
masses it is one half (positronium). -/
theorem reduced_mass (m1 m2 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) :
    1 / (m1 * m2 / (m1 + m2)) = 1 / m1 + 1 / m2
      ∧ m1 * m2 / (m1 + m2) < m1 ∧ m1 * m2 / (m1 + m2) < m2
      ∧ m1 * m1 / (m1 + m1) = m1 / 2 := by
  have hM : 0 < m1 + m2 := by positivity
  refine ⟨by field_simp; ring, ?_, ?_, by field_simp; ring⟩
  · rw [div_lt_iff₀ hM]
    nlinarith [mul_pos h1 h1]
  · rw [div_lt_iff₀ hM]
    nlinarith [mul_pos h2 h2]

/-- §3.A, hydrogen: with the ratio `m_p/m_e = 1836.15267` the reduced mass is
`0.99945… m_e`, between `0.999455` and `0.999456`; the lines move by about `0.054 %`. -/
theorem hydrogen_reduced_mass :
    (0.999455 : ℝ) < 1 * 1836.15267 / (1 + 1836.15267)
      ∧ (1 : ℝ) * 1836.15267 / (1 + 1836.15267) < 0.999456 := by
  constructor <;> norm_num

/-! ## §3.B, §3.C: the mass-weighted geometry of `n` bodies -/

section NBody

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centre of mass of the particles of a finite set `s`. -/
noncomputable def cm (s : Finset ι) (m : ι → ℝ) (x : ι → E) : E :=
  (∑ i ∈ s, m i)⁻¹ • ∑ i ∈ s, m i • x i

/-- The definition, cleared of the division: `∑ mᵢ xᵢ = M X`. -/
theorem sum_smul_eq_mass_smul_cm (s : Finset ι) (m : ι → ℝ) (x : ι → E)
    (hM : ∑ i ∈ s, m i ≠ 0) : ∑ i ∈ s, m i • x i = (∑ i ∈ s, m i) • cm s m x := by
  rw [cm, smul_smul, mul_inv_cancel₀ hM, one_smul]

/-- §3.B. Steiner's identity for any point `c`:
`∑ mᵢ|xᵢ - c|² = ∑ mᵢ|xᵢ|² - 2⟨∑ mᵢxᵢ, c⟩ + M|c|²`. -/
theorem steiner (s : Finset ι) (m : ι → ℝ) (x : ι → E) (c : E) :
    ∑ i ∈ s, m i * ‖x i - c‖ ^ 2
      = ∑ i ∈ s, m i * ‖x i‖ ^ 2 - 2 * ⟪∑ i ∈ s, m i • x i, c⟫ + (∑ i ∈ s, m i) * ‖c‖ ^ 2 := by
  rw [sum_inner, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_sq_real, real_inner_smul_left]
  ring

/-- §3.B. The two subspaces are orthogonal in the mass-weighted inner product: if
`∑ mᵢ xᵢ = 0` (internal motion) and all `yᵢ` equal `c` (centre-of-mass motion), then
`∑ mᵢ ⟨xᵢ, yᵢ⟩ = 0`. -/
theorem cm_orthogonal (s : Finset ι) (m : ι → ℝ) (x : ι → E) (c : E)
    (hx : ∑ i ∈ s, m i • x i = 0) : ∑ i ∈ s, m i * ⟪x i, c⟫ = 0 := by
  have : ∑ i ∈ s, m i * ⟪x i, c⟫ = ⟪∑ i ∈ s, m i • x i, c⟫ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  rw [this, hx, inner_zero_left]

/-- §3.B, §3.C. The projection onto the internal subspace: the vectors `xᵢ - X` satisfy
`∑ mᵢ (xᵢ - X) = 0`. -/
theorem cm_projection_internal (s : Finset ι) (m : ι → ℝ) (x : ι → E)
    (hM : ∑ i ∈ s, m i ≠ 0) : ∑ i ∈ s, m i • (x i - cm s m x) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [sum_smul_eq_mass_smul_cm s m x hM, sub_self]

/-- §3.B. The splitting of the mass-weighted norm into centre of mass and internal motion:
`∑ mᵢ|xᵢ|² = M|X|² + ∑ mᵢ|xᵢ - X|²`. -/
theorem cm_decomposition (s : Finset ι) (m : ι → ℝ) (x : ι → E) (hM : ∑ i ∈ s, m i ≠ 0) :
    ∑ i ∈ s, m i * ‖x i‖ ^ 2
      = (∑ i ∈ s, m i) * ‖cm s m x‖ ^ 2 + ∑ i ∈ s, m i * ‖x i - cm s m x‖ ^ 2 := by
  rw [steiner, sum_smul_eq_mass_smul_cm s m x hM, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-- §3.B. The centre of mass is the nearest constant configuration (so `(X, …, X)` is the
orthogonal projection onto the centre-of-mass subspace): for every point `c`,
`∑ mᵢ|xᵢ - c|² = ∑ mᵢ|xᵢ - X|² + M|c - X|²`. -/
theorem cm_nearest (s : Finset ι) (m : ι → ℝ) (x : ι → E) (hM : ∑ i ∈ s, m i ≠ 0) (c : E) :
    ∑ i ∈ s, m i * ‖x i - c‖ ^ 2
      = ∑ i ∈ s, m i * ‖x i - cm s m x‖ ^ 2 + (∑ i ∈ s, m i) * ‖c - cm s m x‖ ^ 2 := by
  rw [steiner s m x c, steiner s m x (cm s m x), sum_smul_eq_mass_smul_cm s m x hM,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm c (cm s m x)]
  ring

/-- §3.B. The decomposition is unique: if `xᵢ = uᵢ + c` with `∑ mᵢ uᵢ = 0`, then `c` is the
centre of mass. -/
theorem cm_unique (s : Finset ι) (m : ι → ℝ) (x u : ι → E) (c : E) (hM : ∑ i ∈ s, m i ≠ 0)
    (hu : ∑ i ∈ s, m i • u i = 0) (hx : ∀ i ∈ s, x i = u i + c) : c = cm s m x := by
  have : ∑ i ∈ s, m i • x i = (∑ i ∈ s, m i) • c := by
    rw [Finset.sum_smul, ← add_zero (∑ i ∈ s, m i • c), ← hu, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hx i hi, smul_add, add_comm]
  rw [cm, this, smul_smul, inv_mul_cancel₀ hM, one_smul]

omit [InnerProductSpace ℝ E] in
/-- §3.C. The potential does not feel the projection: the differences of the projected
positions are the differences of the positions, so `V(π_X x) = V(x)`. -/
theorem potential_projection [Fintype ι] (V : ι → ι → E → ℝ) (x : ι → E) (X : E) :
    ∑ i, ∑ j, V i j ((x i - X) - (x j - X)) = ∑ i, ∑ j, V i j (x i - x j) := by
  simp

/-- §3.B, §5.C. The internal norm depends only on the distances of pairs:
`∑ᵢⱼ mᵢ mⱼ |xᵢ - xⱼ|² = 2M ∑ mᵢ|xᵢ - X|²`. -/
theorem internal_norm_pairs (s : Finset ι) (m : ι → ℝ) (x : ι → E) (hM : ∑ i ∈ s, m i ≠ 0) :
    ∑ j ∈ s, ∑ i ∈ s, m j * (m i * ‖x i - x j‖ ^ 2)
      = 2 * (∑ i ∈ s, m i) * ∑ i ∈ s, m i * ‖x i - cm s m x‖ ^ 2 := by
  have h1 : ∀ j ∈ s, ∑ i ∈ s, m j * (m i * ‖x i - x j‖ ^ 2)
      = m j * (∑ i ∈ s, m i * ‖x i‖ ^ 2) - 2 * (∑ i ∈ s, m i) * (m j * ⟪cm s m x, x j⟫)
        + (∑ i ∈ s, m i) * (m j * ‖x j‖ ^ 2) := by
    intro j _
    rw [← Finset.mul_sum, steiner s m x (x j), sum_smul_eq_mass_smul_cm s m x hM,
      real_inner_smul_left]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ j ∈ s, m j * ⟪cm s m x, x j⟫ = (∑ i ∈ s, m i) * ‖cm s m x‖ ^ 2 := by
    have : ∑ j ∈ s, m j * ⟪cm s m x, x j⟫ = ⟪cm s m x, ∑ j ∈ s, m j • x j⟫ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
    rw [this, sum_smul_eq_mass_smul_cm s m x hM, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [h2, cm_decomposition s m x hM]
  ring

/-- §5.C. Far out in the internal space two particles are far apart: for positive masses some
pair satisfies `M |xᵢ - xⱼ|² ≥ 2 ∑ mₖ|xₖ - X|²`. So the regions in which two clusters are far
apart cover the sphere at infinity. -/
theorem far_pair (s : Finset ι) (hs : s.Nonempty) (m : ι → ℝ) (hm : ∀ i ∈ s, 0 < m i)
    (x : ι → E) :
    ∃ i ∈ s, ∃ j ∈ s,
      2 * ∑ k ∈ s, m k * ‖x k - cm s m x‖ ^ 2 ≤ (∑ k ∈ s, m k) * ‖x i - x j‖ ^ 2 := by
  have hMpos : 0 < ∑ k ∈ s, m k := Finset.sum_pos hm hs
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (s ×ˢ s)
    (fun p : ι × ι => ‖x p.1 - x p.2‖ ^ 2) (hs.product hs)
  rw [Finset.mem_product] at hp
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  have hle : ∑ j ∈ s, ∑ i ∈ s, m j * (m i * ‖x i - x j‖ ^ 2)
      ≤ ∑ j ∈ s, ∑ i ∈ s, m j * (m i * ‖x p.1 - x p.2‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro i hi
    have := hmax (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (hm i hi).le) (hm j hj).le
  have hrhs : ∑ j ∈ s, ∑ i ∈ s, m j * (m i * ‖x p.1 - x p.2‖ ^ 2)
      = (∑ k ∈ s, m k) * ((∑ k ∈ s, m k) * ‖x p.1 - x p.2‖ ^ 2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [internal_norm_pairs s m x hMpos.ne', hrhs] at hle
  have := le_of_mul_le_mul_left (by linarith : (∑ k ∈ s, m k) * (2 * ∑ k ∈ s, m k * ‖x k - cm s m x‖ ^ 2)
    ≤ (∑ k ∈ s, m k) * ((∑ k ∈ s, m k) * ‖x p.1 - x p.2‖ ^ 2)) hMpos
  exact this

/-- §3.B, the intuition box: in the coordinates `qᵢ = √mᵢ xᵢ`, `πᵢ = pᵢ/√mᵢ` the system is one
particle of mass one: `∑ mᵢ|xᵢ|² = ∑ |qᵢ|²` and `∑ |pᵢ|²/(2mᵢ) = ½ ∑ |πᵢ|²`. -/
theorem mass_one (s : Finset ι) (m : ι → ℝ) (hm : ∀ i ∈ s, 0 < m i) (x p : ι → E) :
    ∑ i ∈ s, m i * ‖x i‖ ^ 2 = ∑ i ∈ s, ‖√(m i) • x i‖ ^ 2
      ∧ ∑ i ∈ s, ‖p i‖ ^ 2 / (2 * m i) = 1 / 2 * ∑ i ∈ s, ‖(√(m i))⁻¹ • p i‖ ^ 2 := by
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm i hi).le]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hm i hi).le]
    have := (hm i hi).ne'
    field_simp

end NBody

/-- §6.A. The same splitting cluster by cluster: if `c i` is the cluster of particle `i` and
`X_k` the centre of mass of cluster `k`, then
`∑ mᵢ|xᵢ|² = ∑ₖ Mₖ|Xₖ|² + ∑ mᵢ|xᵢ - X_{c(i)}|²`: motion of the clusters plus motion inside
them. -/
theorem cluster_form {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq κ] (s : Finset ι) (c : ι → κ) (m : ι → ℝ) (hm : ∀ i ∈ s, 0 < m i) (x : ι → E) :
    ∑ i ∈ s, m i * ‖x i‖ ^ 2
      = ∑ k ∈ s.image c, (∑ i ∈ s with c i = k, m i) * ‖cm (s.filter (c · = k)) m x‖ ^ 2
        + ∑ i ∈ s, m i * ‖x i - cm (s.filter (c · = c i)) m x‖ ^ 2 := by
  have hmaps : ∀ i ∈ s, c i ∈ s.image c := fun i hi => Finset.mem_image_of_mem c hi
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => m i * ‖x i‖ ^ 2),
    ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun i => m i * ‖x i - cm (s.filter (c · = c i)) m x‖ ^ 2),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hk
  have hpos : 0 < ∑ i ∈ s with c i = c i0, m i :=
    Finset.sum_pos (fun i hi => hm i (Finset.mem_filter.mp hi).1)
      ⟨i0, Finset.mem_filter.mpr ⟨hi0, rfl⟩⟩
  rw [cm_decomposition _ m x hpos.ne']
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- §3, Jacobi coordinates of three bodies on a line (or one Cartesian component): with
`y₁ = x₁ - x₂`, `y₂ = x₃ - (m₁x₁ + m₂x₂)/(m₁ + m₂)` and the centre of mass `z`,
`m₁x₁² + m₂x₂² + m₃x₃² = μ₁₂ y₁² + μ₍₁₂₎₃ y₂² + M z²`, where `μ₁₂ = m₁m₂/(m₁ + m₂)` and
`μ₍₁₂₎₃ = (m₁ + m₂)m₃/M`. -/
theorem jacobi_three (m1 m2 m3 x1 x2 x3 : ℝ) (h12 : m1 + m2 ≠ 0) (hM : m1 + m2 + m3 ≠ 0) :
    m1 * x1 ^ 2 + m2 * x2 ^ 2 + m3 * x3 ^ 2
      = m1 * m2 / (m1 + m2) * (x1 - x2) ^ 2
        + (m1 + m2) * m3 / (m1 + m2 + m3) * (x3 - (m1 * x1 + m2 * x2) / (m1 + m2)) ^ 2
        + (m1 + m2 + m3) * ((m1 * x1 + m2 * x2 + m3 * x3) / (m1 + m2 + m3)) ^ 2 := by
  field_simp
  ring

/-! ## §4: cluster decompositions -/

/-- §4.B. The Bell numbers of the lesson (Mathlib's `Nat.bell`): `5` break-ups of three
particles, `15` of four, `52` of five. -/
theorem bell_small : Nat.bell 3 = 5 ∧ Nat.bell 4 = 15 ∧ Nat.bell 5 = 52 := by
  have b3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose]
  have b4 : Nat.bell 4 = 15 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose, b3]
  have b5 : Nat.bell 5 = 52 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose, b3, b4]
  exact ⟨b3, b4, b5⟩

/-- §4.B. The Bell number of ten particles: `115 975`. -/
theorem bell_ten : Nat.bell 10 = 115975 := by
  obtain ⟨b3, b4, b5⟩ := bell_small
  have b6 : Nat.bell 6 = 203 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose, b3, b4, b5]
  have b7 : Nat.bell 7 = 877 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose, b3, b4, b5, b6]
  have b8 : Nat.bell 8 = 4140 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose, b3, b4, b5, b6, b7]
  have b9 : Nat.bell 9 = 21147 := by
    rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ, Nat.choose, b3, b4, b5, b6, b7, b8]
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  simp [Finset.sum_range_succ, Nat.choose, b3, b4, b5, b6, b7, b8, b9]

/-- §4.B. The five break-ups of three particles, counted as Mathlib's `Finpartition`s of the set
`{0, 1, 2}`. -/
theorem finpartition_three :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 3))) = 5 := by
  decide +kernel

/-- §4.B. Break-ups into exactly two clusters: the Stirling number of the second kind
`S(n + 1, 2)` is `2ⁿ - 1` (three for three particles, seven for four). -/
theorem stirling_two (n : ℕ) : Nat.stirlingSecond (n + 1) 2 = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, ih, Nat.stirlingSecond_one_right]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- §4.B. The break-ups sorted by the number of clusters: `1 + 3 + 1 = 5` for three particles
and `1 + 7 + 6 + 1 = 15` for four (Stirling numbers of the second kind). -/
theorem bell_by_clusters :
    (Nat.stirlingSecond 3 1 = 1 ∧ Nat.stirlingSecond 3 2 = 3 ∧ Nat.stirlingSecond 3 3 = 1)
      ∧ (Nat.stirlingSecond 4 1 = 1 ∧ Nat.stirlingSecond 4 2 = 7 ∧ Nat.stirlingSecond 4 3 = 6
        ∧ Nat.stirlingSecond 4 4 = 1) := by
  decide

/-- §4.B. Break-ups into two clusters, counted directly: a set of `N ≥ 1` particles has
`2^N - 2` subsets that are neither empty nor everything, and the complement of such a subset is
another one of them; so there are `(2^N - 2)/2 = 2^{N-1} - 1` unordered pairs of clusters. -/
theorem two_cluster_count (N : ℕ) (hN : 1 ≤ N) :
    ((Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => S ≠ ∅ ∧ S ≠ Finset.univ)).card = 2 * (2 ^ (N - 1) - 1)
      ∧ ∀ S : Finset (Fin N), S ≠ ∅ ∧ S ≠ Finset.univ →
        (Sᶜ ≠ ∅ ∧ Sᶜ ≠ Finset.univ) ∧ Sᶜ ≠ S := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  constructor
  · have hf : (Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => S ≠ ∅ ∧ S ≠ Finset.univ) = Finset.univ \ {∅, Finset.univ} := by
      ext S
      simp
    have hne : (∅ : Finset (Fin N)) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
    rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [Nat.add_sub_cancel, pow_succ]
    omega
  · rintro S ⟨h0, h1⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [Finset.compl_eq_empty_iff] using h1
    · simpa using h0
    · intro h
      obtain ⟨a⟩ := this
      by_cases ha : a ∈ S
      · have : a ∈ Sᶜ := by rw [h]; exact ha
        exact (Finset.mem_compl.mp this) ha
      · have : a ∈ Sᶜ := Finset.mem_compl.mpr ha
        rw [h] at this
        exact ha this

/-- §4.A. `V = V_a + I_a`: the pairs split into those inside a cluster and those between two
clusters (`c i` is the cluster of particle `i`). -/
theorem cluster_split {ι κ : Type*} [Fintype ι] [DecidableEq κ] (c : ι → κ) (V : ι → ι → ℝ) :
    ∑ i, ∑ j, V i j
      = ∑ i, ∑ j, (if c i = c j then V i j else 0) + ∑ i, ∑ j, (if c i = c j then 0 else V i j) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- §4.C. The potential inside the clusters does not change when the clusters are shifted
rigidly relative to each other: shifts `h` with `hᵢ = hⱼ` whenever `i`, `j` are in the same
cluster. -/
theorem cluster_translation {ι κ G : Type*} [Fintype ι] [DecidableEq κ] [AddCommGroup G]
    (c : ι → κ) (V : ι → ι → G → ℝ) (x h : ι → G) (hh : ∀ i j, c i = c j → h i = h j) :
    ∑ i, ∑ j, (if c i = c j then V i j ((x i + h i) - (x j + h j)) else 0)
      = ∑ i, ∑ j, (if c i = c j then V i j (x i - x j) else 0) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hc
  · rw [hh i j hc, add_sub_add_right_eq_sub]
  · rfl

/-! ## §5: the HVZ theorem, the algebraic steps -/

/-- §5.B. The estimate of the Weyl sequence: if `H = H_a + I_a`, the operator `T` commutes with
`H_a` and preserves the norm, then
`‖(H - λ) T ψ‖ ≤ ‖(H_a - λ) ψ‖ + ‖I_a T ψ‖`. -/
theorem weyl_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H Ha Ia T : E →ₗ[ℂ] E) (hH : H = Ha + Ia) (hcomm : ∀ v, Ha (T v) = T (Ha v))
    (hiso : ∀ v, ‖T v‖ = ‖v‖) (lam : ℂ) (ψ : E) :
    ‖H (T ψ) - lam • T ψ‖ ≤ ‖Ha ψ - lam • ψ‖ + ‖Ia (T ψ)‖ := by
  have e : H (T ψ) - lam • T ψ = T (Ha ψ - lam • ψ) + Ia (T ψ) := by
    rw [hH, LinearMap.add_apply, hcomm, map_sub, map_smul]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (by rw [hiso])

/-- §5.B. Hence, if the inter-cluster term dies along a sequence of shifts `T_k`, then for
every `δ > 0` eventually `‖(H - λ) T_k ψ‖ < ‖(H_a - λ) ψ‖ + δ`: approximate eigenvectors of
`H_a` give approximate eigenvectors of `H`. -/
theorem weyl_shift_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H Ha Ia : E →ₗ[ℂ] E) (T : ℕ → E →ₗ[ℂ] E) (hH : H = Ha + Ia)
    (hcomm : ∀ k v, Ha (T k v) = T k (Ha v)) (hiso : ∀ k v, ‖T k v‖ = ‖v‖) (lam : ℂ) (ψ : E)
    (hI : Filter.Tendsto (fun k => ‖Ia (T k ψ)‖) Filter.atTop (nhds 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in Filter.atTop, ‖H (T k ψ) - lam • T k ψ‖ < ‖Ha ψ - lam • ψ‖ + δ := by
  filter_upwards [hI.eventually (gt_mem_nhds hδ)] with k hk
  have := weyl_shift H Ha Ia (T k) hH (hcomm k) (hiso k) lam ψ
  linarith

/-- §5.C. The sum of the localized lower bounds: if the `J_a` are symmetric with
`∑ J_a² = 1` and `⟨u, H_a u⟩ ≥ Σ_a |u|²` with `Σ_a ≥ Σ` for every `a`, then
`∑ ⟨v, J_a H_a J_a v⟩ ≥ Σ |v|²`. -/
theorem localization_lower_bound {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset κ) (J Ha : κ → E →ₗ[ℝ] E) (hJ : ∀ a ∈ s, ∀ u v, ⟪J a u, v⟫ = ⟪u, J a v⟫)
    (h1 : ∀ v, ∑ a ∈ s, J a (J a v) = v) (Sig : ℝ) (Siga : κ → ℝ)
    (hmin : ∀ a ∈ s, Sig ≤ Siga a) (hH : ∀ a ∈ s, ∀ u, Siga a * ‖u‖ ^ 2 ≤ ⟪u, Ha a u⟫)
    (v : E) : Sig * ‖v‖ ^ 2 ≤ ∑ a ∈ s, ⟪v, J a (Ha a (J a v))⟫ := by
  have hsum : ∑ a ∈ s, ‖J a v‖ ^ 2 = ‖v‖ ^ 2 := by
    have : ∑ a ∈ s, ‖J a v‖ ^ 2 = ⟪v, ∑ a ∈ s, J a (J a v)⟫ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun a ha => by
        rw [← hJ a ha, real_inner_self_eq_norm_sq]
    rw [this, h1, real_inner_self_eq_norm_sq]
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [← hJ a ha]
  exact (mul_le_mul_of_nonneg_right (hmin a ha) (sq_nonneg _)).trans (hH a ha _)

/-- §5.C. The double commutator in one dimension, for `H = -(ħ²/2) d²/dx²`:
`[j, [j, H]] f = j² Hf - 2 j H(jf) + H(j²f) = -ħ² j'² f`, with the second derivatives of `jf`
and of `j·(jf)` computed by the product rule. -/
theorem double_commutator_one_dim (hbar : ℝ) (j j' f f' : ℝ → ℝ) (j'' f'' x : ℝ)
    (hj : ∀ y, HasDerivAt j (j' y) y) (hj' : HasDerivAt j' j'' x)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    let A := j'' * f x + 2 * j' x * f' x + j x * f''
    let B := j'' * (j x * f x) + 2 * j' x * (j' x * f x + j x * f' x) + j x * A
    HasDerivAt (fun y => j' y * f y + j y * f' y) A x
      ∧ HasDerivAt (fun y => j' y * (j y * f y) + j y * (j' y * f y + j y * f' y)) B x
      ∧ j x * (j x * (-(hbar ^ 2 / 2) * f'') - -(hbar ^ 2 / 2) * A)
          - (j x * (-(hbar ^ 2 / 2) * A) - -(hbar ^ 2 / 2) * B)
        = -hbar ^ 2 * j' x ^ 2 * f x := by
  intro A B
  obtain ⟨p1, p2⟩ := QMPerturbation.product_second_derivative j j' f f' j'' f'' x hj hj' hf hf'
  obtain ⟨-, q2⟩ := QMPerturbation.product_second_derivative j j' (fun y => j y * f y)
    (fun y => j' y * f y + j y * f' y) j'' A x hj hj' p1 p2
  refine ⟨p2, q2, ?_⟩
  simp only [A, B]
  ring

/-- §5.C. A function homogeneous of degree zero has a gradient homogeneous of degree `-1`:
if `j(t y) = j(y)` for all `y`, then `∇j(t x) = ∇j(x)/t`; hence `|∇j_a|² = O(|x|⁻²)`. -/
theorem homogeneous_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : E → ℝ) (t : ℝ) (ht : t ≠ 0) (hhom : ∀ y, j (t • y) = j y) (x : E)
    (L0 L : E →L[ℝ] ℝ) (h0 : HasFDerivAt j L0 x) (h1 : HasFDerivAt j L (t • x)) :
    L = t⁻¹ • L0 ∧ ‖L‖ = ‖L0‖ / |t| := by
  have hs : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul t
  have hc : HasFDerivAt (fun y : E => j (t • y)) (L.comp (t • ContinuousLinearMap.id ℝ E)) x :=
    h1.comp x hs
  rw [show (fun y : E => j (t • y)) = j from funext hhom] at hc
  have e : L.comp (t • ContinuousLinearMap.id ℝ E) = L0 := hc.unique h0
  have e2 : L = t⁻¹ • L0 := by
    rw [← e]
    ext v
    simp [smul_smul, inv_mul_cancel₀ ht]
  refine ⟨e2, ?_⟩
  rw [e2, norm_smul, norm_inv, Real.norm_eq_abs]
  ring

/-- §5.C and the 🔷 box. From `χ_a` with `∑ χ_b² > 0` the functions
`j_a = χ_a/√(∑ χ_b²)` satisfy `∑ j_a² = 1`. -/
theorem normalize_partition {κ : Type*} (s : Finset κ) (χ : κ → ℝ)
    (h : 0 < ∑ b ∈ s, χ b ^ 2) : ∑ a ∈ s, (χ a / √(∑ b ∈ s, χ b ^ 2)) ^ 2 = 1 := by
  simp only [div_pow, Real.sq_sqrt h.le]
  rw [← Finset.sum_div, div_self h.ne']

/-! ## §5.D: three particles on a line -/

/-- §5.D. Two of the three collision lines in the plane `X` of three particles on a line, for
masses `m₁, m₂, m₃`: `u = (m₃, m₃, -(m₁ + m₂))` spans `x₁ = x₂` and
`v = (-(m₂ + m₃), m₁, m₁)` spans `x₂ = x₃`; both lie in `X` (`∑ mᵢuᵢ = 0`), and in the
mass-weighted inner product the angle `θ` between them has
`cos²θ = m₁m₃/((m₁ + m₂)(m₂ + m₃))`, that is `tan²θ = m₂M/(m₁m₃)`. -/
theorem collision_angle (m1 m2 m3 : ℝ) :
    let uv := m1 * m3 * -(m2 + m3) + m2 * m3 * m1 + m3 * -(m1 + m2) * m1
    let uu := m1 * m3 ^ 2 + m2 * m3 ^ 2 + m3 * (m1 + m2) ^ 2
    let vv := m1 * (m2 + m3) ^ 2 + m2 * m1 ^ 2 + m3 * m1 ^ 2
    (m1 * m3 + m2 * m3 + m3 * -(m1 + m2) = 0 ∧ m1 * -(m2 + m3) + m2 * m1 + m3 * m1 = 0)
      ∧ uv ^ 2 * ((m1 + m2) * (m2 + m3)) = m1 * m3 * (uu * vv)
      ∧ (uu * vv - uv ^ 2) * (m1 * m3) = m2 * (m1 + m2 + m3) * uv ^ 2 := by
  refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- §5.D. For equal masses the cosine is `-3/(√6·√6) = -1/2 = cos(2π/3)`: the three collision
lines meet at `60°`, as in the figure. -/
theorem collision_angle_equal :
    ((1 : ℝ) * 1 * -(1 + 1) + 1 * 1 * 1 + 1 * -(1 + 1) * 1) / (√6 * √6) = cos (2 * π / 3)
      ∧ cos (π / 3) = 1 / 2 := by
  have h6 : √6 * √6 = (6 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hc : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  refine ⟨?_, cos_pi_div_three⟩
  rw [h6, hc]
  norm_num

/-- §5.D. For any positive masses the three angles between the collision lines, with
`tan²θₖ = mₖM/(mᵢmⱼ)`, add up to `π`: the three lines cut the plane into six sectors. -/
theorem collision_angles_sum (m1 m2 m3 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3) :
    arctan √(m1 * (m1 + m2 + m3) / (m2 * m3)) + arctan √(m2 * (m1 + m2 + m3) / (m1 * m3))
      + arctan √(m3 * (m1 + m2 + m3) / (m1 * m2)) = π := by
  set M := m1 + m2 + m3 with hMdef
  have hM : 0 < M := by positivity
  set t1 := √(m1 * M / (m2 * m3)) with ht1
  set t2 := √(m2 * M / (m1 * m3)) with ht2
  set t3 := √(m3 * M / (m1 * m2)) with ht3
  have p1 : 0 < t1 := Real.sqrt_pos.mpr (by positivity)
  have p3 : 0 < t3 := Real.sqrt_pos.mpr (by positivity)
  have e3 : t1 * t2 * m3 = M := by
    rw [ht1, ht2, ← Real.sqrt_mul (by positivity),
      show m1 * M / (m2 * m3) * (m2 * M / (m1 * m3)) = (M / m3) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
    field_simp
  have e1 : t2 * t3 * m1 = M := by
    rw [ht2, ht3, ← Real.sqrt_mul (by positivity),
      show m2 * M / (m1 * m3) * (m3 * M / (m1 * m2)) = (M / m1) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
    field_simp
  have e2 : t1 * t3 * m2 = M := by
    rw [ht1, ht3, ← Real.sqrt_mul (by positivity),
      show m1 * M / (m2 * m3) * (m3 * M / (m1 * m2)) = (M / m2) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
    field_simp
  have hsum : M * (t1 + t2 + t3) = M * (t1 * t2 * t3) := by
    rw [hMdef] at e1 e2 e3 ⊢
    linear_combination (-t1) * e1 + (-t2) * e2 + (-t3) * e3
  have hsum' : t1 + t2 + t3 = t1 * t2 * t3 := mul_left_cancel₀ hM.ne' hsum
  have h12 : 1 < t1 * t2 := by
    have : t1 * t2 = M / m3 := by
      field_simp
      linarith
    rw [this, lt_div_iff₀ h3, hMdef]
    linarith
  rw [arctan_add_eq_add_pi h12 p1]
  have : (t1 + t2) / (1 - t1 * t2) = -t3 := by
    rw [div_eq_iff (by linarith)]
    linarith
  rw [this, arctan_neg]
  ring

/-! ## §6: thresholds -/

/-- §4.C, §6.A. If the internal energies `S` of the clusters have a least element `Σ_a`, the
sums `E + t` with `E ∈ S` and a kinetic energy `t ≥ 0` of the centres of mass fill exactly
`[Σ_a, ∞)`. -/
theorem cluster_spectrum (S : Set ℝ) (Sig : ℝ) (h : IsLeast S Sig) :
    Set.image2 (· + ·) S (Set.Ici 0) = Set.Ici Sig := by
  ext E
  simp only [Set.mem_image2, Set.mem_Ici]
  constructor
  · rintro ⟨e, he, t, ht, rfl⟩
    have := h.2 he
    linarith
  · intro hE
    exact ⟨Sig, h.1, E - Sig, by linarith, by ring⟩

/-- §6.B. The staircase of continua: if the set of thresholds `τ` has a least element `Σ`, the
union of the half-lines `[λ, ∞)`, `λ ∈ τ`, is `[Σ, ∞)`. -/
theorem staircase_union (τ : Set ℝ) (Sig : ℝ) (h : IsLeast τ Sig) :
    ⋃ lam ∈ τ, Set.Ici lam = Set.Ici Sig := by
  ext E
  simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop]
  constructor
  · rintro ⟨lam, hl, hE⟩
    exact (h.2 hl).trans hE
  · intro hE
    exact ⟨Sig, h.1, hE⟩

open Matrix in
/-- §6.A. `H_a = H^a ⊗ 1 + 1 ⊗ T_a` in a finite model with diagonal matrices: the Kronecker sum
of `diag(a)` and `diag(b)` is diagonal with the entries `aᵢ + bⱼ`, so its spectrum is the set of
sums. -/
theorem kronecker_sum_diagonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (a : m → ℝ) (b : n → ℝ) :
    kroneckerMap (· * ·) (diagonal a) (1 : Matrix n n ℝ)
        + kroneckerMap (· * ·) (1 : Matrix m m ℝ) (diagonal b)
      = diagonal (fun p : m × n => a p.1 + b p.2) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [diagonal_apply, Prod.mk.injEq]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

/-- §6.C, §8.A. A hydrogen-like series `-Z²/(2n²)`, `n = 1, 2, …`: the energies increase
strictly, are all negative and tend to `0`; so they are infinitely many and accumulate at the
threshold. -/
theorem rydberg_series (Z : ℝ) (hZ : Z ≠ 0) :
    StrictMono (fun n : ℕ => -Z ^ 2 / (2 * ((n : ℝ) + 1) ^ 2))
      ∧ (∀ n : ℕ, -Z ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) < 0)
      ∧ Filter.Tendsto (fun n : ℕ => -Z ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) Filter.atTop (nhds 0) := by
  have hZ2 : 0 < Z ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    rw [neg_div, neg_div, neg_lt_neg_iff]
    apply div_lt_div_of_pos_left hZ2 (by positivity)
    nlinarith
  · intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [neg_div, neg_lt_zero]
    positivity
  · apply Filter.Tendsto.div_atTop tendsto_const_nhds
    apply Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1

/-- §6.C. The thresholds of helium are the levels of the ion He⁺, `Z = 2`:
`-Z²/(2n²) = -2/n²`; the first two are `-2` and `-1/2`. -/
theorem helium_thresholds (n : ℝ) (hn : n ≠ 0) :
    -(2 : ℝ) ^ 2 / (2 * n ^ 2) = -2 / n ^ 2
      ∧ (-2 : ℝ) / 1 ^ 2 = -2 ∧ (-2 : ℝ) / 2 ^ 2 = -0.5 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp

/-- §6.C. The order of the levels in the picture of helium (hartrees): the two bound states
quoted lie below the threshold `Σ = -2`, the state `2s²` at `-0.78` lies between the first two
thresholds, hence inside the continuum. -/
theorem helium_staircase :
    (-2.904 : ℝ) < -2.175 ∧ (-2.175 : ℝ) < -2 ∧ (-2 : ℝ) < -0.78 ∧ (-0.78 : ℝ) < -0.5
      ∧ (-0.5 : ℝ) < 0 := by
  norm_num

/-- §6.C. The ionization energy of helium: `-2 - (-2.904) = 0.904` hartree, which with
`1` hartree `= 27.2114 eV` is between `24.59` and `24.61 eV`. -/
theorem helium_ionization :
    (-2 : ℝ) - (-2.904) = 0.904 ∧ (24.59 : ℝ) < 0.904 * 27.2114
      ∧ (0.904 : ℝ) * 27.2114 < 24.61 := by
  norm_num

/-! ## §7: exponential decay -/

/-- §7.A, §7.B. The positivity `Σ - E - ħ²α²/2 > 0` holds exactly when
`α < √(2(Σ - E))/ħ` (for `α ≥ 0`). -/
theorem agmon_rate_iff (hbar α Sig E : ℝ) (hh : 0 < hbar) (hα : 0 ≤ α) :
    0 < Sig - E - hbar ^ 2 * α ^ 2 / 2 ↔ α < √(2 * (Sig - E)) / hbar := by
  rw [lt_div_iff₀ hh, Real.lt_sqrt (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- §7.A, the sanity check on hydrogen: `E = -1/2`, `Σ = 0`, `ħ = 1` give the limit rate
`√(2(Σ - E))/ħ = 1`. -/
theorem decay_rate_units : √(2 * (0 - (-(1 / 2) : ℝ))) / 1 = 1 := by
  norm_num

/-- §7.A, the sanity check on hydrogen, the other side: for `α ≥ 1` the radial integral
`∫₀^∞ r² e^{-2r} e^{2αr} dr` of the ground state `e^{-r}` diverges (the integrand is not
integrable). With `QMPerturbation.decay_integral` the rate `1` is sharp. -/
theorem decay_integral_diverges (α : ℝ) (hα : 1 ≤ α) :
    ¬ MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * (exp (-(2 * r)) * exp (2 * α * r)))
      (Set.Ioi 0) := by
  intro h
  apply not_integrableOn_Ioi_rpow 2
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => x ^ (2 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (measurable_id.pow_const (2 : ℝ)).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono' h hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), ← exp_add]
  have : 1 ≤ exp (-(2 * r) + 2 * α * r) := by
    apply Real.one_le_exp
    nlinarith
  nlinarith [sq_nonneg r]

/-- §7.B. Conjugation with a general weight `f` in one dimension:
`(e^{-f}u)' = e^{-f}(u' - f'u)`, `(e^{-f}u)'' = e^{-f}(u'' - 2f'u' - f''u + f'²u)`, hence
`e^{f}(-(e^{-f}u)'') = -u'' - f'²u + (f'u' + (f'u)')`: the weight lowers the energy by `|f'|²`
and adds the first-order term `f'∂ + ∂f'`. -/
theorem conjugation_general_weight (f f' u u' : ℝ → ℝ) (f'' u'' x : ℝ)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x)
    (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    (∀ y, HasDerivAt (fun y => exp (-f y) * u y) (exp (-f y) * (u' y - f' y * u y)) y)
      ∧ HasDerivAt (fun y => exp (-f y) * (u' y - f' y * u y))
        (exp (-f x) * (u'' - 2 * f' x * u' x - f'' * u x + f' x ^ 2 * u x)) x
      ∧ exp (f x) * (-(exp (-f x) * (u'' - 2 * f' x * u' x - f'' * u x + f' x ^ 2 * u x)))
        = -u'' - f' x ^ 2 * u x + (f' x * u' x + (f'' * u x + f' x * u' x)) := by
  have he : ∀ y, HasDerivAt (fun y : ℝ => exp (-f y)) (exp (-f y) * -f' y) y :=
    fun y => (hf y).neg.exp
  refine ⟨fun y => ?_, ?_, ?_⟩
  · have h := (he y).mul (hu y)
    convert h using 1
    ring
  · have h := (he x).mul (hu'.sub (hf'.mul (hu x)))
    convert h using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  · have h1 : exp (f x) * exp (-f x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination -(u'' - 2 * f' x * u' x - f'' * u x + f' x ^ 2 * u x) * h1

/-- §7.B. Why the first-order term drops out of the real part: `u · (f'u' + (f'u)')` is the
total derivative of `f'u²`, so its integral over the line vanishes for `u` of compact
support. -/
theorem antisymmetric_total_derivative (f' u u' : ℝ → ℝ) (f'' x : ℝ)
    (hf' : HasDerivAt f' f'' x) (hu : HasDerivAt u (u' x) x) :
    HasDerivAt (fun y => f' y * u y ^ 2) (u x * (f' x * u' x + (f'' * u x + f' x * u' x))) x := by
  have h := hf'.mul (hu.pow 2)
  convert h using 1
  simp
  ring

/-- §7.A, the intuition box: with `κ = √(2(Σ - E))` the function `e^{-κr}` solves the
equation of the forbidden region `-½u'' + Σu = Eu` (`ħ = 1`). -/
theorem tunnel_solution (Sig E r : ℝ) (hE : E ≤ Sig) :
    let κ := √(2 * (Sig - E))
    HasDerivAt (fun y => exp (-(κ * y))) (-κ * exp (-(κ * r))) r
      ∧ HasDerivAt (fun y => -κ * exp (-(κ * y))) (κ ^ 2 * exp (-(κ * r))) r
      ∧ -(1 / 2) * (κ ^ 2 * exp (-(κ * r))) + Sig * exp (-(κ * r)) = E * exp (-(κ * r)) := by
  intro κ
  have hκ : κ ^ 2 = 2 * (Sig - E) := Real.sq_sqrt (by linarith)
  have h1 : ∀ y, HasDerivAt (fun y => exp (-(κ * y))) (-κ * exp (-(κ * y))) y := by
    intro y
    have e : (fun y : ℝ => exp (-(κ * y))) = fun y => exp (-κ * y) := by
      funext y
      rw [neg_mul]
    have h := ((hasDerivAt_id' y).const_mul (-κ)).exp
    rw [e]
    convert h using 1
    rw [show -κ * y = -(κ * y) by ring]
    ring
  refine ⟨h1 r, ?_, ?_⟩
  · have := (h1 r).const_mul (-κ)
    convert this using 1
    ring
  · rw [hκ]
    ring

/-! ## §8: how many bound states -/

/-- §8.B. Dilation of a radial integral: `∫₀^∞ g(r/k) rᵖ dr = k^{p+1} ∫₀^∞ g(s) sᵖ ds`. -/
theorem dilation_moment (g : ℝ → ℝ) (k : ℝ) (hk : 0 < k) (p : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), g (r / k) * r ^ p
      = k ^ (p + 1) * ∫ s in Set.Ioi (0 : ℝ), g s * s ^ p := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun s => g s * (k * s) ^ p) 0
    (inv_pos.mpr hk)
  have e1 : ∀ r : ℝ, g (k⁻¹ * r) * (k * (k⁻¹ * r)) ^ p = g (r / k) * r ^ p := by
    intro r
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, inv_mul_eq_div]
  have e2 : ∀ s : ℝ, g s * (k * s) ^ p = k ^ p * (g s * s ^ p) := by
    intro s
    ring
  simp only [e1, e2, mul_zero, inv_inv, smul_eq_mul] at h
  rw [h, MeasureTheory.integral_const_mul]
  ring

/-- §8.B. The trial functions `f_k(x) = k^{-3/2} f(x/k)` for radial `f`: the norm does not
depend on `k`, the kinetic energy scales like `k⁻²` and the Coulomb energy like `k⁻¹`
(radial integrals; `f'(r/k)/k` is the derivative of `f(r/k)`). -/
theorem dilation_scaling (f f' : ℝ → ℝ) (k : ℝ) (hk : 0 < k) :
    (∫ r in Set.Ioi (0 : ℝ), f (r / k) ^ 2 / k ^ 3 * r ^ 2
        = ∫ s in Set.Ioi (0 : ℝ), f s ^ 2 * s ^ 2)
      ∧ (∫ r in Set.Ioi (0 : ℝ), (f' (r / k) / k) ^ 2 / k ^ 3 * r ^ 2
        = (∫ s in Set.Ioi (0 : ℝ), f' s ^ 2 * s ^ 2) / k ^ 2)
      ∧ (∫ r in Set.Ioi (0 : ℝ), f (r / k) ^ 2 / k ^ 3 * r ^ 1
        = (∫ s in Set.Ioi (0 : ℝ), f s ^ 2 * s ^ 1) / k) := by
  have hk0 : k ≠ 0 := hk.ne'
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ r : ℝ, f (r / k) ^ 2 / k ^ 3 * r ^ 2
        = (k ^ 3)⁻¹ * ((fun s => f s ^ 2) (r / k) * r ^ 2) := by
      intro r
      ring
    simp only [e]
    rw [MeasureTheory.integral_const_mul, dilation_moment (fun s => f s ^ 2) k hk 2]
    field_simp
  · have e : ∀ r : ℝ, (f' (r / k) / k) ^ 2 / k ^ 3 * r ^ 2
        = (k ^ 5)⁻¹ * ((fun s => f' s ^ 2) (r / k) * r ^ 2) := by
      intro r
      field_simp
    simp only [e]
    rw [MeasureTheory.integral_const_mul, dilation_moment (fun s => f' s ^ 2) k hk 2]
    field_simp
  · have e : ∀ r : ℝ, f (r / k) ^ 2 / k ^ 3 * r ^ 1
        = (k ^ 3)⁻¹ * ((fun s => f s ^ 2) (r / k) * r ^ 1) := by
      intro r
      ring
    simp only [e]
    rw [MeasureTheory.integral_const_mul, dilation_moment (fun s => f s ^ 2) k hk 1]
    field_simp

/-- §8.B. Along `k = 2ʲ` the bound `-c₁q/k + c₂/k²` is negative from some `j` on: infinitely
many trial states have energy below the threshold. -/
theorem dyadic_negative (c1 c2 q : ℝ) (h1 : 0 < c1) (hq : 0 < q) :
    ∃ J : ℕ, ∀ j ≥ J, -(c1 * q) / (2 : ℝ) ^ j + c2 / ((2 : ℝ) ^ j) ^ 2 < 0 := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (c2 / (q * c1)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨J, fun j hj => ?_⟩
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  have hle : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have := (QMPerturbation.dilation_negative c1 c2 q ((2 : ℝ) ^ j) h1 hq hpos).mpr
    (lt_of_lt_of_le hJ hle)
  have e : -(c1 * q) / (2 : ℝ) ^ j + c2 / ((2 : ℝ) ^ j) ^ 2
      = c2 / ((2 : ℝ) ^ j) ^ 2 - q * c1 / (2 : ℝ) ^ j := by ring
  rw [e]
  exact this

/-- §8.B. The trial states do not overlap: if `f` vanishes outside `[1, 2)`, the dilated
functions `f(r/2ⁱ)` and `f(r/2ʲ)`, `i < j`, live on the disjoint shells `[2ⁱ, 2ⁱ⁺¹)` and
`[2ʲ, 2ʲ⁺¹)`, their product is zero and so is its integral. -/
theorem dyadic_trial_orthogonal (f : ℝ → ℝ) (hf : ∀ r, r ∉ Set.Ico (1 : ℝ) 2 → f r = 0)
    (i j : ℕ) (hij : i < j) :
    (∀ r : ℝ, f (r / 2 ^ i) * f (r / 2 ^ j) = 0) ∧ ∫ r : ℝ, f (r / 2 ^ i) * f (r / 2 ^ j) = 0 := by
  have key : ∀ r : ℝ, f (r / 2 ^ i) * f (r / 2 ^ j) = 0 := by
    intro r
    by_contra hne
    have hi : r / 2 ^ i ∈ Set.Ico (1 : ℝ) 2 := by
      by_contra h
      exact hne (by rw [hf _ h, zero_mul])
    have hj : r / 2 ^ j ∈ Set.Ico (1 : ℝ) 2 := by
      by_contra h
      exact hne (by rw [hf _ h, mul_zero])
    have pi : (0 : ℝ) < 2 ^ i := by positivity
    have pj : (0 : ℝ) < 2 ^ j := by positivity
    have h1 : r < 2 * 2 ^ i := (div_lt_iff₀ pi).mp hi.2
    have h2 : 1 * 2 ^ j ≤ r := (le_div_iff₀ pj).mp hj.1
    have h3 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
    rw [pow_succ] at h3
    linarith
  exact ⟨key, by simp [key]⟩

/-- §8.B, the min-max step in finite dimension: if a trial vector has
`Re⟨v, Tv⟩ < c |v|²` for a symmetric operator `T`, then `T` has an eigenvalue below `c`. -/
theorem trial_state_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E)
    (hT : T.IsSymmetric) (c : ℝ) (v : E) (hv : (inner ℂ v (T v)).re < c * ‖v‖ ^ 2) :
    ∃ i : Fin n, hT.eigenvalues hn i < c := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hcoef : ∀ k, inner ℂ (hT.eigenvectorBasis hn k) (T v)
      = ((hT.eigenvalues hn k : ℝ) : ℂ) * inner ℂ (hT.eigenvectorBasis hn k) v := by
    intro k
    rw [← hT (hT.eigenvectorBasis hn k) v, hT.apply_eigenvectorBasis, inner_smul_left]
    simp
  have hterm : ∀ k, (inner ℂ v (hT.eigenvectorBasis hn k)
      * inner ℂ (hT.eigenvectorBasis hn k) (T v)).re
      = hT.eigenvalues hn k * ‖inner ℂ (hT.eigenvectorBasis hn k) v‖ ^ 2 := by
    intro k
    rw [hcoef, ← inner_conj_symm v (hT.eigenvectorBasis hn k), mul_left_comm,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have key : (inner ℂ v (T v)).re
      = ∑ k, hT.eigenvalues hn k * ‖inner ℂ (hT.eigenvectorBasis hn k) v‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner v (T v), Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have hge : c * ‖v‖ ^ 2 ≤ (inner ℂ v (T v)).re := by
    rw [key, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right v, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcon k) (sq_nonneg _)
  linarith

/-- §8.A. The border `|x|⁻²` in the radial equation: `u = √r` solves `-u'' - u/(4r²) = 0`
(the constant `1/4` of Hardy's inequality). -/
theorem hardy_critical (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun y => √y) (1 / (2 * √r)) r
      ∧ HasDerivAt (fun y => 1 / (2 * √y)) (-(1 / (4 * r * √r))) r
      ∧ -(-(1 / (4 * r * √r))) - 1 / 4 * √r / r ^ 2 = 0 := by
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  have h1 : HasDerivAt (fun y => √y) (1 / (2 * √r)) r := Real.hasDerivAt_sqrt hr.ne'
  refine ⟨h1, ?_, ?_⟩
  · have := (h1.const_mul 2).inv (by positivity)
    convert this using 1
    · funext y
      simp
    · field_simp
      nlinarith
  · field_simp
    nlinarith

/-- §8.A. Above the border the solutions oscillate: for `ν ≠ 0`, `u = √r cos(ν ln r)` solves
`-u'' - (ν² + 1/4) u/r² = 0`, and it has the infinitely many zeros
`r = e^{(2k+1)π/(2ν)}`, `k ∈ ℤ`. -/
theorem inverse_square_oscillation (ν r : ℝ) (hr : 0 < r) (hν : ν ≠ 0) :
    HasDerivAt (fun y => √y * cos (ν * log y))
        (1 / (2 * √r) * cos (ν * log r) - √r * (sin (ν * log r) * (ν / r))) r
      ∧ HasDerivAt (fun y => 1 / (2 * √y) * cos (ν * log y) - √y * (sin (ν * log y) * (ν / y)))
        (-((ν ^ 2 + 1 / 4) * (√r * cos (ν * log r)) / r ^ 2)) r
      ∧ ∀ k : ℤ, √(exp ((2 * k + 1) * π / (2 * ν)))
          * cos (ν * log (exp ((2 * k + 1) * π / (2 * ν)))) = 0 := by
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  have hsq : HasDerivAt (fun y => √y) (1 / (2 * √r)) r := Real.hasDerivAt_sqrt hr.ne'
  have hL : HasDerivAt (fun y => ν * log y) (ν / r) r := by
    have := (Real.hasDerivAt_log hr.ne').const_mul ν
    convert this using 1
    rw [div_eq_mul_inv]
  have hc : HasDerivAt (fun y => cos (ν * log y)) (-sin (ν * log r) * (ν / r)) r := hL.cos
  have hsn : HasDerivAt (fun y => sin (ν * log y)) (cos (ν * log r) * (ν / r)) r := hL.sin
  have hinv : HasDerivAt (fun y => 1 / (2 * √y)) (-(1 / (4 * r * √r))) r :=
    (hardy_critical r hr).2.1
  have hdiv : HasDerivAt (fun y : ℝ => ν / y) (-ν / r ^ 2) r := by
    have := (hasDerivAt_inv hr.ne').const_mul ν
    convert this using 1
    · funext y
      rw [div_eq_mul_inv]
    · ring
  refine ⟨?_, ?_, ?_⟩
  · have := hsq.mul hc
    convert this using 1
    ring
  · have := (hinv.mul hc).sub (hsq.mul (hsn.mul hdiv))
    convert this using 1
    simp only [Pi.mul_apply]
    field_simp
    ring_nf
    have h3 : √r ^ 2 = r := by rw [sq]; exact hss
    simp only [h3]
    ring
  · intro k
    rw [Real.log_exp]
    have : ν * ((2 * k + 1) * π / (2 * ν)) = (2 * k + 1) * π / 2 := by
      field_simp
    rw [this, Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩, mul_zero]

/-- §8.C. The Efimov ratio: lengths grow by the factor `22.7` from one state to the next, and
energies by its square, `22.7² = 515.29`, between `515` and `516`. -/
theorem efimov_ratio : (515 : ℝ) < 22.7 ^ 2 ∧ (22.7 : ℝ) ^ 2 < 516 := by
  norm_num

/-- §8.C. Lieb's bound `N < 2Z + 1` means `N ≤ 2Z`: hydrogen (`Z = 1`) can hold two electrons,
as in H⁻, but not three. -/
theorem lieb_bound (N Z : ℕ) : (N < 2 * Z + 1 ↔ N ≤ 2 * Z) ∧ (2 < 2 * 1 + 1) ∧ ¬ (3 < 2 * 1 + 1) := by
  omega

/-! ## §9: scattering -/

/-- §9.A. A channel with internal energy `E` and free centres of mass has the energies
`E + |k|²/(2m)`, which fill `[E, ∞)` (from `QMPerturbation.threshold_sweep`). -/
theorem channel_spectrum (E m : ℝ) (hm : 0 < m) :
    Set.range (fun k : ℝ => E + k ^ 2 / (2 * m)) = Set.Ici E :=
  QMPerturbation.threshold_sweep E m hm

/-- §9.B. The intertwining property of a wave operator: if `A` and `B` are one-parameter
families of continuous maps with `A(s + t) = A(s) A(t)`, `B(s + t) = B(t) B(s)`
(think `A(t) = e^{iHt/ħ}`, `B(t) = e^{-iH₀t/ħ}`), and `A(t) B(t) v → Ω v` for every `v`, then
`A(s) Ω B(s) = Ω` for every `s`. -/
theorem wave_operator_intertwines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : ℝ → E →L[ℂ] E) (hA : ∀ s t, A (s + t) = (A s).comp (A t))
    (hB : ∀ s t, B (s + t) = (B t).comp (B s)) (Ω : E → E)
    (hlim : ∀ v, Filter.Tendsto (fun t => A t (B t v)) Filter.atTop (nhds (Ω v)))
    (s : ℝ) (v : E) : A s (Ω (B s v)) = Ω v := by
  have h1 : Filter.Tendsto (fun t => A (s + t) (B (s + t) v)) Filter.atTop (nhds (Ω v)) :=
    (hlim v).comp (Filter.tendsto_atTop_add_const_left _ s Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun t => A (s + t) (B (s + t) v)) Filter.atTop
      (nhds (A s (Ω (B s v)))) := by
    have := ((A s).continuous.tendsto _).comp (hlim (B s v))
    refine this.congr fun t => ?_
    simp [hA s t, hB s t]
  exact tendsto_nhds_unique h2 h1

/-- §9.B. A strong limit of norm-preserving maps preserves the norm: a wave operator is an
isometry. -/
theorem strong_limit_isometry {E : Type*} [NormedAddCommGroup E] (W : ℝ → E → E) (Ω : E → E)
    (hiso : ∀ t v, ‖W t v‖ = ‖v‖)
    (hlim : ∀ v, Filter.Tendsto (fun t => W t v) Filter.atTop (nhds (Ω v))) (v : E) :
    ‖Ω v‖ = ‖v‖ := by
  have h1 : Filter.Tendsto (fun t => ‖W t v‖) Filter.atTop (nhds ‖Ω v‖) :=
    (continuous_norm.tendsto _).comp (hlim v)
  simp only [hiso] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- §9.C. The border between short and long range: `t^{-μ}` is integrable on `(1, ∞)` exactly
when `μ > 1` (Mathlib's `integrableOn_Ioi_rpow_iff`), and then the integral is `1/(μ - 1)`. -/
theorem cook_integrability (μ : ℝ) :
    (MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-μ)) (Set.Ioi 1) ↔ 1 < μ)
      ∧ (1 < μ → ∫ t in Set.Ioi (1 : ℝ), t ^ (-μ) = 1 / (μ - 1)) := by
  constructor
  · rw [integrableOn_Ioi_rpow_iff one_pos]
    constructor <;> intro h <;> linarith
  · intro h
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    have : μ - 1 ≠ 0 := by linarith
    have : -μ + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- §11, the first exercise: a plane wave is not normalizable, `|e^{ikx}|² = 1` is not
integrable over the line. -/
theorem plane_wave_not_normalizable (k : ℝ) :
    ¬ MeasureTheory.Integrable (fun x : ℝ => ‖Complex.exp ((k * x : ℝ) * Complex.I)‖ ^ 2) := by
  have e : (fun x : ℝ => ‖Complex.exp ((k * x : ℝ) * Complex.I)‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext x
    rw [Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [e, MeasureTheory.integrable_const_iff]
  rintro (h | h)
  · exact one_ne_zero h
  · have := h.measure_univ_lt_top
    simp at this

end QMManyBody
