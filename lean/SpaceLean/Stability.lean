/-
Lyapunov stability (lesson `lyapunov_stability`).

* Definitions for a flow `φ : ℝ → E → E` on a normed space with the equilibrium `0`: `IsStable`,
  `IsAttracting`, `IsAsymptoticallyStable`, `IsUnstable`.
* The direct method: `lyapunov_nonincreasing`, `lyapunov_decay` (a function along a solution),
  `stable_of_lyapunov` with the explicit `δ = ε √(α/β)`, `asymptoticallyStable_of_lyapunov`.
* Linear systems: `lyapunov_derivative` (`Aᵀ P + P A = -Q` gives `(yᵀ P y)' = -yᵀ Q y`, every
  dimension), `linear_decay`, and the matrix `P` for the matrix `!![-1, 10; 0, -2]` of lesson `linear_systems_matrix_exponential`.
* Examples by the definitions: the centre, the spiral, the transient matrix, the shear and the
  saddle (flows of `MatrixExp`), and the scalar equations `x' = -x³`, `x' = x³`.
* Energy as a Lyapunov function: `energy_derivative`, the pendulum with and without friction.
* Lyapunov exponents: the saddle, the top of the pendulum, Jacobi fields (`Comparison`).

In the examples the plane `Fin 2 → ℝ` carries Mathlib's norm of a product, the largest coordinate.
Mathlib has no Lyapunov stability; the definitions here are ours.
-/
import Mathlib
import SpaceLean.MatrixExp
import SpaceLean.Comparison

open NormedSpace Filter Topology

namespace Stability

/-! ## The definitions -/

section Definitions
variable {E : Type*} [NormedAddCommGroup E]

/-- **Lyapunov stability** of the equilibrium `0` of a flow: what starts within `δ` stays within
`ε` for all later times. -/
def IsStable (φ : ℝ → E → E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x‖ < δ → ∀ t ≥ 0, ‖φ t x‖ < ε

/-- The equilibrium `0` attracts a neighbourhood: what starts within `δ` tends to `0`. -/
def IsAttracting (φ : ℝ → E → E) : Prop :=
  ∃ δ > 0, ∀ x, ‖x‖ < δ → Tendsto (fun t => φ t x) atTop (𝓝 0)

/-- **Asymptotic stability**: stable and attracting. -/
def IsAsymptoticallyStable (φ : ℝ → E → E) : Prop := IsStable φ ∧ IsAttracting φ

/-- **Unstable**: not stable. -/
def IsUnstable (φ : ℝ → E → E) : Prop := ¬ IsStable φ

/-- Unstable, spelled out: some `ε` is reached from arbitrarily close to the equilibrium. -/
theorem unstable_iff (φ : ℝ → E → E) :
    IsUnstable φ ↔ ∃ ε > 0, ∀ δ > 0, ∃ x, ‖x‖ < δ ∧ ∃ t ≥ 0, ε ≤ ‖φ t x‖ := by
  simp only [IsUnstable, IsStable]
  push Not
  rfl

/-- An asymptotically stable equilibrium is stable. -/
theorem IsAsymptoticallyStable.isStable {φ : ℝ → E → E} (h : IsAsymptoticallyStable φ) :
    IsStable φ := h.1

/-- A flow that stretches no vector by more than the factor `C` is stable, with `δ = ε / C`. -/
theorem stable_of_norm_le (φ : ℝ → E → E) (C : ℝ) (hC : 0 < C)
    (h : ∀ x t, 0 ≤ t → ‖φ t x‖ ≤ C * ‖x‖) : IsStable φ := by
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, fun x hx t ht => ?_⟩
  calc ‖φ t x‖ ≤ C * ‖x‖ := h x t ht
    _ < C * (ε / C) := by gcongr
    _ = ε := by field_simp

/-- Exponential decay, `‖φ t x‖ ≤ C e^{-ct} ‖x‖` with `c > 0`, gives asymptotic stability. -/
theorem asymptoticallyStable_of_decay (φ : ℝ → E → E) (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ x t, 0 ≤ t → ‖φ t x‖ ≤ C * Real.exp (-(c * t)) * ‖x‖) :
    IsAsymptoticallyStable φ := by
  constructor
  · refine stable_of_norm_le φ C hC (fun x t ht => (h x t ht).trans ?_)
    have h1 : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have := norm_nonneg x
    nlinarith [mul_nonneg hC.le this]
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(c * t)) * ‖x‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa using (h1.const_mul C).mul_const ‖x‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using h x t ht

end Definitions

/-! ## The direct method -/

section Direct

/-- A function with a derivative `≤ 0` on `[0, ∞)` does not exceed its value at `0`. -/
theorem lyapunov_nonincreasing (v v' : ℝ → ℝ) (hv : ∀ t, HasDerivAt v (v' t) t)
    (h : ∀ t, 0 ≤ t → v' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : v t ≤ v 0 := by
  have hanti : AntitoneOn v (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x => (hv x).continuousAt).continuousOn
    · exact fun x _ => (hv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hv x).deriv]
      exact h x (le_of_lt hx)
  exact hanti (by simp) ht ht

/-- If `v' ≤ -c v` on `[0, ∞)`, then `v(t) ≤ v(0) e^{-ct}`: the integrating factor `e^{ct}`. -/
theorem lyapunov_decay (v v' : ℝ → ℝ) (c : ℝ) (hv : ∀ t, HasDerivAt v (v' t) t)
    (h : ∀ t, 0 ≤ t → v' t ≤ -c * v t) {t : ℝ} (ht : 0 ≤ t) :
    v t ≤ v 0 * Real.exp (-c * t) := by
  have hw : ∀ u, HasDerivAt (fun u => v u * Real.exp (c * u))
      (v' u * Real.exp (c * u) + v u * (c * Real.exp (c * u))) u :=
    fun u => (hv u).mul (MatrixExp.hasDerivAt_exp_mul c u)
  have h1 := lyapunov_nonincreasing (fun u => v u * Real.exp (c * u)) _ hw (fun u hu => by
    have hp := Real.exp_pos (c * u)
    have := h u hu
    nlinarith) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  have e : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-c * t)
  calc v t = v t * Real.exp (c * t) * Real.exp (-c * t) := by
        rw [mul_assoc, mul_comm (Real.exp (c * t)), e, mul_one]
    _ ≤ v 0 * Real.exp (-c * t) := by gcongr

variable {E : Type*} [NormedAddCommGroup E]

/-- **Lyapunov's theorem with an explicit `δ`.** If `α ‖x‖² ≤ V x ≤ β ‖x‖²` and `V` does not
grow along the flow, then what starts within `ε √(α/β)` stays within `ε`. -/
theorem lyapunov_delta (φ : ℝ → E → E) (V : E → ℝ) (α β : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hlow : ∀ x, α * ‖x‖ ^ 2 ≤ V x)
    (hup : ∀ x, V x ≤ β * ‖x‖ ^ 2) (hV : ∀ x t, 0 ≤ t → V (φ t x) ≤ V x)
    (ε : ℝ) (hε : 0 < ε) (x : E) (hx : ‖x‖ < ε * Real.sqrt (α / β)) (t : ℝ)
    (ht : 0 ≤ t) : ‖φ t x‖ < ε := by
  have hsq : Real.sqrt (α / β) ^ 2 = α / β := Real.sq_sqrt (div_pos hα hβ).le
  have h1 : ‖x‖ ^ 2 < (ε * Real.sqrt (α / β)) ^ 2 := by
    have := norm_nonneg x
    nlinarith
  have h2 : β * ‖x‖ ^ 2 < α * ε ^ 2 := by
    have e : β * (ε * Real.sqrt (α / β)) ^ 2 = α * ε ^ 2 := by
      rw [mul_pow, hsq]; field_simp
    nlinarith
  have h3 : α * ‖φ t x‖ ^ 2 < α * ε ^ 2 :=
    lt_of_le_of_lt ((hlow _).trans ((hV x t ht).trans (hup x))) h2
  have h4 : ‖φ t x‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left h3 hα.le
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h4

/-- **Lyapunov's theorem on stability** (the direct method), for a function between two
multiples of the square of the norm. -/
theorem stable_of_lyapunov (φ : ℝ → E → E) (V : E → ℝ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hlow : ∀ x, α * ‖x‖ ^ 2 ≤ V x) (hup : ∀ x, V x ≤ β * ‖x‖ ^ 2)
    (hV : ∀ x t, 0 ≤ t → V (φ t x) ≤ V x) : IsStable φ := fun ε hε =>
  ⟨ε * Real.sqrt (α / β), mul_pos hε (Real.sqrt_pos.mpr (div_pos hα hβ)),
    fun x hx t ht => lyapunov_delta φ V α β hα hβ hlow hup hV ε hε x hx t ht⟩

/-- **Lyapunov's theorem on asymptotic stability**, exponential form: if `V` decays like
`e^{-ct}` along the flow, the equilibrium is asymptotically stable. -/
theorem asymptoticallyStable_of_lyapunov (φ : ℝ → E → E) (V : E → ℝ) (α β c : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (hc : 0 < c) (hlow : ∀ x, α * ‖x‖ ^ 2 ≤ V x) (hup : ∀ x, V x ≤ β * ‖x‖ ^ 2)
    (hV : ∀ x t, 0 ≤ t → V (φ t x) ≤ V x * Real.exp (-(c * t))) :
    IsAsymptoticallyStable φ := by
  have hVnn : ∀ x, 0 ≤ V x := fun x => le_trans (by positivity) (hlow x)
  constructor
  · refine stable_of_lyapunov φ V α β hα hβ hlow hup (fun x t ht => (hV x t ht).trans ?_)
    have h1 : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [hVnn x]
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    have hlim : Tendsto (fun t : ℝ => V x / α * Real.exp (-(c * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa using h1.const_mul (V x / α)
    have hsq : Tendsto (fun t : ℝ => ‖φ t x‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]
      exact (hlow _).trans (hV x t ht)
    have hnorm : Tendsto (fun t : ℝ => ‖φ t x‖) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end Direct

/-! ## Linear systems: Lyapunov's equation -/

section LyapunovEquation
open Matrix
variable {n : Type*} [Fintype n]

/-- **Lyapunov's equation.** Along a solution of `y' = A y`, if `Aᵀ P + P A = -Q`, then the
derivative of `yᵀ P y` is `-yᵀ Q y`. Every dimension. -/
theorem lyapunov_derivative (A P Q : Matrix n n ℝ) (hPQ : Aᵀ * P + P * A = -Q)
    (y : ℝ → n → ℝ) (t : ℝ) (hy : HasDerivAt y (A *ᵥ y t) t) :
    HasDerivAt (fun u => y u ⬝ᵥ P *ᵥ y u) (-(y t ⬝ᵥ Q *ᵥ y t)) t := by
  have hy' : ∀ i, HasDerivAt (fun u => y u i) ((A *ᵥ y t) i) t := hasDerivAt_pi.1 hy
  have hP : ∀ i, HasDerivAt (fun u => (P *ᵥ y u) i) ((P *ᵥ (A *ᵥ y t)) i) t := by
    intro i
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum (fun j _ => (hy' j).const_mul (P i j))
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hy' i).mul (hP i))
  have e1 : (A *ᵥ y t) ⬝ᵥ (P *ᵥ y t) = y t ⬝ᵥ ((Aᵀ * P) *ᵥ y t) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Aᵀ, Matrix.vecMul_transpose]
  have e2 : y t ⬝ᵥ (P *ᵥ (A *ᵥ y t)) = y t ⬝ᵥ ((P * A) *ᵥ y t) := by
    rw [Matrix.mulVec_mulVec]
  have e : -(y t ⬝ᵥ Q *ᵥ y t)
      = ∑ i, ((A *ᵥ y t) i * (P *ᵥ y t) i + y t i * (P *ᵥ (A *ᵥ y t)) i) := by
    rw [Finset.sum_add_distrib]
    change _ = (A *ᵥ y t) ⬝ᵥ (P *ᵥ y t) + y t ⬝ᵥ (P *ᵥ (A *ᵥ y t))
    rw [e1, e2, ← dotProduct_add, ← Matrix.add_mulVec, hPQ, Matrix.neg_mulVec, dotProduct_neg]
  rw [e]
  exact h

/-- If moreover `c · yᵀ P y ≤ yᵀ Q y` for every vector, then `yᵀ P y` decays like `e^{-ct}`
along every solution of `y' = A y`. -/
theorem linear_decay (A P Q : Matrix n n ℝ) (hPQ : Aᵀ * P + P * A = -Q) (c : ℝ)
    (hQ : ∀ x : n → ℝ, c * (x ⬝ᵥ P *ᵥ x) ≤ x ⬝ᵥ Q *ᵥ x)
    (y : ℝ → n → ℝ) (hy : ∀ t, HasDerivAt y (A *ᵥ y t) t) {t : ℝ} (ht : 0 ≤ t) :
    y t ⬝ᵥ P *ᵥ y t ≤ (y 0 ⬝ᵥ P *ᵥ y 0) * Real.exp (-c * t) :=
  lyapunov_decay (fun u => y u ⬝ᵥ P *ᵥ y u) (fun u => -(y u ⬝ᵥ Q *ᵥ y u)) c
    (fun u => lyapunov_derivative A P Q hPQ y u (hy u))
    (fun u _ => by have := hQ (y u); linarith) ht

/-- The matrix `!![-1, 10; 0, -2]` of lesson `linear_systems_matrix_exponential`: `P = !![1/2, 5/3; 5/3, 103/12]` solves
Lyapunov's equation with `Q = 1`. -/
theorem lyapunov_grows_first :
    (!![(-1:ℝ), 10; 0, -2])ᵀ * !![(1/2:ℝ), 5/3; 5/3, 103/12]
      + !![(1/2:ℝ), 5/3; 5/3, 103/12] * !![(-1:ℝ), 10; 0, -2] = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The quadratic form of that `P`, written out. -/
theorem grows_first_form (x y : ℝ) :
    ![x, y] ⬝ᵥ !![(1/2:ℝ), 5/3; 5/3, 103/12] *ᵥ ![x, y]
      = x ^ 2 / 2 + 10 / 3 * x * y + 103 / 12 * y ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- That `P` is positive definite: its form lies between `(x² + y²)/6` and `9 (x² + y²)`;
its determinant is `109/72`. -/
theorem grows_first_positive (x y : ℝ) :
    (x ^ 2 + y ^ 2) / 6 ≤ x ^ 2 / 2 + 10 / 3 * x * y + 103 / 12 * y ^ 2 ∧
    x ^ 2 / 2 + 10 / 3 * x * y + 103 / 12 * y ^ 2 ≤ 9 * (x ^ 2 + y ^ 2) ∧
    (!![(1/2:ℝ), 5/3; 5/3, 103/12]).det = 109 / 72 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (x + 5 * y), sq_nonneg y]
  · nlinarith [sq_nonneg (51 * x - 10 * y), sq_nonneg y, sq_nonneg x]
  · rw [Matrix.det_fin_two]; norm_num

/-- The eigenvalues of that `P` are the roots of `λ² - (109/12) λ + 109/72`; they lie in
`(0.169, 0.170)` and `(8.913, 8.914)`, so `√(α/β)` is about `1/7.24`. -/
theorem grows_first_eigenvalues :
    (0.169 : ℝ) ^ 2 - 109 / 12 * 0.169 + 109 / 72 > 0 ∧
    (0.170 : ℝ) ^ 2 - 109 / 12 * 0.170 + 109 / 72 < 0 ∧
    (8.913 : ℝ) ^ 2 - 109 / 12 * 8.913 + 109 / 72 < 0 ∧
    (8.914 : ℝ) ^ 2 - 109 / 12 * 8.914 + 109 / 72 > 0 := by
  norm_num

end LyapunovEquation

/-! ## The eigenvalues of a linear system -/

section Eigenvalues
open Matrix
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The eigenvalues decide.** If every (complex) eigenvalue of the real matrix `A` has a negative real
part, then `‖e^{tA} x‖ ≤ C e^{-ct} ‖x‖` with `c > 0`. -/
theorem decay_of_eigenvalues (A : Matrix n n ℝ)
    (h : ∀ l ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), l.re < 0) :
    ∃ C > 0, ∃ c > 0, ∀ (x : n → ℝ) (t : ℝ), 0 ≤ t →
      ‖exp (t • A) *ᵥ x‖ ≤ C * Real.exp (-(c * t)) * ‖x‖ := by
  obtain ⟨ω, hω, h⟩ := MatrixExp.exists_rate _ h
  obtain ⟨M, hM0, hM⟩ := MatrixExp.growth_bound _ h
  refine ⟨M, hM0, -ω, by linarith, fun x t ht => ?_⟩
  refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
  gcongr
  rw [← MatrixExp.norm_map_ofReal, MatrixExp.exp_map_ofReal]
  refine (hM t ht).trans (le_of_eq ?_)
  ring_nf

theorem asymptoticallyStable_of_eigenvalues (A : Matrix n n ℝ)
    (h : ∀ l ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), l.re < 0) :
    IsAsymptoticallyStable fun t (x : n → ℝ) => exp (t • A) *ᵥ x := by
  obtain ⟨C, hC, c, hc, h⟩ := decay_of_eigenvalues A h
  exact asymptoticallyStable_of_decay _ C c hC hc h

/-- **One eigenvalue on the right is enough for instability.** -/
theorem unstable_of_eigenvalue (A : Matrix n n ℝ) {l : ℂ}
    (hl : l ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ))) (h : 0 < l.re) :
    IsUnstable fun t (x : n → ℝ) => exp (t • A) *ᵥ x := by
  -- an eigenvector, with complex coordinates
  obtain ⟨z, hz0, hz⟩ : ∃ z : n → ℂ, z ≠ 0 ∧ A.map ((↑) : ℝ → ℂ) *ᵥ z = l • z := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hl
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hl
    refine ⟨z, hz0, ?_⟩
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hz
    exact (sub_eq_zero.mp hz).symm
  intro hst
  obtain ⟨δ, hδ, hs⟩ := hst 1 one_pos
  set r : ℝ := δ / (2 * (‖z‖ + 1)) with hr
  have hz1 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr0 : 0 < r := by positivity
  have hrz : r * ‖z‖ < δ := by
    rw [hr, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set x : n → ℝ := fun i => r * (z i).re with hx
  set y : n → ℝ := fun i => r * (z i).im with hy
  have hxn : ‖x‖ < δ := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) hrz
    rw [hx, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    gcongr
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z i)
  have hyn : ‖y‖ < δ := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) hrz
    rw [hy, Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    gcongr
    exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm z i)
  -- the two real motions are the parts of one complex one
  have key : ∀ (t : ℝ) (i : n), (((exp (t • A) *ᵥ x) i : ℝ) : ℂ) +
      ((exp (t • A) *ᵥ y) i : ℝ) * Complex.I = r * (Complex.exp (t * l) * z i) := by
    intro t i
    have h1 : exp ((t : ℂ) • A.map ((↑) : ℝ → ℂ)) *ᵥ z = Complex.exp (t * l) • z :=
      MatrixExp.exp_mulVec_eigen (by rw [Matrix.smul_mulVec, hz, smul_smul])
    have h2 := congrFun h1 i
    rw [← MatrixExp.exp_map_ofReal] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hx, hy]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← Complex.re_add_im (z j)]
    ring
  -- so the complex one stays below 2
  have hle : ∀ t : ℝ, 0 ≤ t → r * (Real.exp (t * l.re) * ‖z‖) ≤ 2 := by
    intro t ht
    have h1 : ‖(fun i => (r : ℂ) * (Complex.exp (t * l) * z i))‖ ≤ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
      rw [← key t i]
      have hx1 := (norm_le_pi_norm (exp (t • A) *ᵥ x) i).trans (hs x hxn t ht).le
      have hy1 := (norm_le_pi_norm (exp (t • A) *ᵥ y) i).trans (hs y hyn t ht).le
      calc _ ≤ ‖(((exp (t • A) *ᵥ x) i : ℝ) : ℂ)‖ + ‖((exp (t • A) *ᵥ y) i : ℝ) * Complex.I‖ :=
            norm_add_le _ _
        _ ≤ 1 + 1 := by
            gcongr
            · rwa [Complex.norm_real]
            · rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
        _ = 2 := by norm_num
    have h2 : (fun i => (r : ℂ) * (Complex.exp (t * l) * z i)) = ((r : ℂ) * Complex.exp (t * l)) • z := by
      ext i; simp [mul_assoc]
    rw [h2, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp] at h1
    have h3 : ((t : ℂ) * l).re = t * l.re := by simp
    rw [h3] at h1
    linarith [mul_assoc r (Real.exp (t * l.re)) ‖z‖]
  -- but it grows
  have h4 := hle (2 / (r * ‖z‖ * l.re)) (by positivity)
  have h5 : 2 / (r * ‖z‖ * l.re) * l.re = 2 / (r * ‖z‖) := by field_simp
  rw [h5] at h4
  have h6 := Real.add_one_le_exp (2 / (r * ‖z‖))
  have h7 : r * ‖z‖ * (2 / (r * ‖z‖)) = 2 := by field_simp
  have h8 : 0 < r * ‖z‖ := by positivity
  nlinarith

end Eigenvalues

/-! ## Flows of the plane -/

section Plane
open Matrix
open scoped Matrix.Norms.Operator

/-- The flow of the linear system `y' = A y` in the plane: `x ↦ e^{tA} x`. -/
noncomputable def linFlow (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  exp (t • A) *ᵥ x

/-- A matrix with entries of absolute value at most `c` stretches the norm at most `2c` times. -/
theorem norm_mulVec_le (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (h : ∀ i j, |M i j| ≤ c)
    (x : Fin 2 → ℝ) : ‖M *ᵥ x‖ ≤ 2 * c * ‖x‖ := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 0)
  have hx : ∀ j, |x j| ≤ ‖x‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : |M i 0 * x 0| ≤ c * ‖x‖ := by
    rw [abs_mul]; exact mul_le_mul (h i 0) (hx 0) (abs_nonneg _) hc
  have h1 : |M i 1 * x 1| ≤ c * ‖x‖ := by
    rw [abs_mul]; exact mul_le_mul (h i 1) (hx 1) (abs_nonneg _) hc
  calc |M i 0 * x 0 + M i 1 * x 1| ≤ |M i 0 * x 0| + |M i 1 * x 1| := abs_add_le _ _
    _ ≤ 2 * c * ‖x‖ := by linarith

/-- The norm of a vector of the plane is at least each coordinate. -/
theorem coord_le_norm (x : Fin 2 → ℝ) (i : Fin 2) : x i ≤ ‖x‖ :=
  (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)

/-- The norm of the vector `![a, b]` is below `δ` when both coordinates are. -/
theorem norm_pair_lt (a b δ : ℝ) (hδ : 0 < δ) (ha : |a| < δ) (hb : |b| < δ) : ‖![a, b]‖ < δ := by
  refine (pi_norm_lt_iff hδ).mpr (fun i => ?_)
  fin_cases i <;> simpa [Real.norm_eq_abs]

/-- **The centre.** The flow of `x'' + x = 0` keeps `x² + v²`: orbits are circles. -/
theorem centre_invariant (t : ℝ) (x : Fin 2 → ℝ) :
    (linFlow !![(0:ℝ), -1; 1, 0] t x) 0 ^ 2 + (linFlow !![(0:ℝ), -1; 1, 0] t x) 1 ^ 2
      = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [linFlow, MatrixExp.exp_rotation]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The centre is stable. -/
theorem centre_stable : IsStable (linFlow !![(0:ℝ), -1; 1, 0]) := by
  refine stable_of_norm_le _ 2 two_pos (fun x t _ => ?_)
  have h := norm_mulVec_le (exp (t • !![(0:ℝ), -1; 1, 0])) 1 (fun i j => by
    rw [MatrixExp.exp_rotation]
    fin_cases i <;> fin_cases j <;>
      simp [Real.abs_cos_le_one, Real.abs_sin_le_one]) x
  simpa [linFlow] using h

/-- The centre is not attracting: after the time `2πk` every point is back where it started. -/
theorem centre_not_attracting : ¬ IsAttracting (linFlow !![(0:ℝ), -1; 1, 0]) := by
  rintro ⟨δ, hδ, h⟩
  have hx : ‖![δ / 2, 0]‖ < δ :=
    norm_pair_lt _ _ δ hδ (by rw [abs_of_pos (by positivity)]; linarith) (by simpa using hδ)
  have h1 := h _ hx
  have hseq : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h2 := h1.comp hseq
  have hconst : ∀ k : ℕ, linFlow !![(0:ℝ), -1; 1, 0] ((k : ℝ) * (2 * Real.pi)) ![δ / 2, 0]
      = ![δ / 2, 0] := by
    intro k
    have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 :=
      Real.sin_eq_zero_iff.mpr ⟨2 * k, by push_cast; ring⟩
    simp only [linFlow, MatrixExp.exp_rotation]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hs, Real.cos_nat_mul_two_pi]
  have h3 : Tendsto (fun _ : ℕ => (![δ / 2, 0] : Fin 2 → ℝ)) atTop (𝓝 0) := by
    refine h2.congr (fun k => ?_)
    simp only [Function.comp_def]
    exact hconst k
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  have h5 := congrFun h4 0
  simp at h5
  linarith

/-- The centre is stable and not asymptotically stable. -/
theorem centre_not_asymptotically_stable :
    IsStable (linFlow !![(0:ℝ), -1; 1, 0]) ∧
      ¬ IsAsymptoticallyStable (linFlow !![(0:ℝ), -1; 1, 0]) :=
  ⟨centre_stable, fun h => centre_not_attracting h.2⟩

/-- The spiral: for `A = !![-1, -1; 1, -1]`, `e^{tA}` is the rotation by `t` shrunk by `e^{-t}`. -/
theorem spiral_exp (t : ℝ) :
    exp (t • !![(-1:ℝ), -1; 1, -1]) =
      Real.exp (-t) • !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := by
  have h := MatrixExp.exp_of_complex_pair (!![(-1:ℝ), -1; 1, -1]) (-1) 1 one_ne_zero (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]) t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The spiral is asymptotically stable. -/
theorem spiral_asymptotically_stable : IsAsymptoticallyStable (linFlow !![(-1:ℝ), -1; 1, -1]) := by
  refine asymptoticallyStable_of_decay _ 2 1 two_pos one_pos (fun x t _ => ?_)
  have hp := Real.exp_pos (-t)
  have h := norm_mulVec_le (exp (t • !![(-1:ℝ), -1; 1, -1])) (Real.exp (-t)) (fun i j => by
    rw [spiral_exp]
    fin_cases i <;> fin_cases j <;>
      simp [abs_mul, abs_of_pos hp, Real.abs_cos_le_one, Real.abs_sin_le_one,
        mul_le_of_le_one_right hp.le]) x
  simpa [linFlow] using h

/-- The matrix `!![-1, 10; 0, -2]` of lesson `linear_systems_matrix_exponential`, which grows first, is asymptotically stable. -/
theorem transient_asymptotically_stable :
    IsAsymptoticallyStable (linFlow !![(-1:ℝ), 10; 0, -2]) := by
  refine asymptoticallyStable_of_decay _ 20 1 (by norm_num) one_pos (fun x t ht => ?_)
  have hp := Real.exp_pos (-t)
  have hq := Real.exp_pos (-(2 * t))
  have hle : Real.exp (-(2 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have h := norm_mulVec_le (exp (t • !![(-1:ℝ), 10; 0, -2])) (10 * Real.exp (-t)) (fun i j => by
    rw [MatrixExp.exp_triangular_two _ _ _ _ (by norm_num)]
    have e1 : Real.exp (-1 * t) = Real.exp (-t) := by ring_nf
    fin_cases i <;> fin_cases j
    · simp [abs_of_pos hp]; linarith
    · simp only [e1]
      norm_num
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp; positivity
    · simp [abs_of_pos hq]; linarith) x
  have e : 2 * (10 * Real.exp (-t)) = 20 * Real.exp (-(1 * t)) := by ring_nf
  rw [e] at h
  simpa [linFlow] using h

/-- **The free particle.** Both eigenvalues are `0`, and the equilibrium is unstable: the point
`(0, δ/2)` reaches the distance `1` at the time `2/δ`. -/
theorem shear_unstable : IsUnstable (linFlow !![(0:ℝ), 1; 0, 0]) := by
  rw [unstable_iff]
  refine ⟨1, one_pos, fun δ hδ => ⟨![0, δ / 2], ?_, 2 / δ, by positivity, ?_⟩⟩
  · exact norm_pair_lt _ _ δ hδ (by simpa using hδ) (by rw [abs_of_pos (by positivity)]; linarith)
  · have h := MatrixExp.free_particle 0 (δ / 2) (2 / δ)
    have h0 : (linFlow !![(0:ℝ), 1; 0, 0] (2 / δ) ![0, δ / 2]) 0 = 1 := by
      show (exp ((2 / δ) • !![(0:ℝ), 1; 0, 0]) *ᵥ ![0, δ / 2]) 0 = 1
      rw [h]
      simp; field_simp
    calc (1:ℝ) = _ := h0.symm
      _ ≤ _ := coord_le_norm _ 0

/-- **The saddle** `!![0, 1; 1, 0]` is unstable: the point `(δ/2, δ/2)` moves to `e^{t}` times
itself. -/
theorem saddle_unstable : IsUnstable (linFlow !![(0:ℝ), 1; 1, 0]) := by
  rw [unstable_iff]
  refine ⟨1, one_pos, fun δ hδ => ⟨![δ / 2, δ / 2], ?_, 2 / δ, by positivity, ?_⟩⟩
  · have : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
    exact norm_pair_lt _ _ δ hδ this this
  · have h0 : (linFlow !![(0:ℝ), 1; 1, 0] (2 / δ) ![δ / 2, δ / 2]) 0
        = Real.exp (2 / δ) * (δ / 2) := by
      simp only [linFlow, MatrixExp.exp_boost]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← add_mul, Real.cosh_add_sinh]
    have h1 : 1 ≤ Real.exp (2 / δ) * (δ / 2) := by
      have := Real.add_one_le_exp (2 / δ)
      have hd : 2 / δ * (δ / 2) = 1 := by field_simp
      nlinarith
    calc (1:ℝ) ≤ _ := h1
      _ = _ := h0.symm
      _ ≤ _ := coord_le_norm _ 0

/-- Along the unstable direction of the saddle a deviation `d` grows to `e^{t} d`; along the
stable one it shrinks to `e^{-t} d`. -/
theorem saddle_directions (t d : ℝ) :
    linFlow !![(0:ℝ), 1; 1, 0] t ![d, d] = ![Real.exp t * d, Real.exp t * d] ∧
    linFlow !![(0:ℝ), 1; 1, 0] t ![d, -d] = ![Real.exp (-t) * d, -(Real.exp (-t) * d)] := by
  simp only [linFlow, MatrixExp.exp_boost]
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      rw [← add_mul] <;> simp [Real.cosh_add_sinh, add_comm]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      rw [Real.cosh_eq, Real.sinh_eq] <;> ring

/-- A volume-preserving linear flow is never attracting: if `tr A = 0`, then `e^{tA}` does not
tend to `0`, because its determinant is `1` (`MatrixExp.det_exp`). -/
theorem trace_zero_not_contracting {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) (hA : A.trace = 0) :
    ¬ Tendsto (fun t : ℝ => exp (t • A)) atTop (𝓝 0) := by
  intro h
  have hdet : Tendsto (fun t : ℝ => (exp (t • A)).det) atTop (𝓝 ((0 : Matrix n n ℝ).det)) :=
    ((continuous_id.matrix_det).tendsto 0).comp h
  have h1 : ∀ t : ℝ, (exp (t • A)).det = 1 := fun t => by
    rw [MatrixExp.det_exp, Matrix.trace_smul, hA]; simp
  simp only [h1] at hdet
  rw [Matrix.det_zero] at hdet
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdet)

/-- **Bridge to lesson `hamiltonian_quantum_transition`.** A linear Hamiltonian flow `e^{tJS}`, `S` symmetric, is never
attracting: by Liouville it keeps the volume. -/
theorem hamiltonian_not_contracting {l : Type*} [DecidableEq l] [Fintype l] [Nonempty l]
    (S : Matrix (l ⊕ l) (l ⊕ l) ℝ) (hS : Sᵀ = S) :
    ¬ Tendsto (fun t : ℝ => exp (t • (Matrix.J l ℝ * S))) atTop (𝓝 0) :=
  trace_zero_not_contracting _ (Hamilton.hamiltonian_trace_zero S hS)

end Plane

/-! ## Where the linear part decides nothing -/

section Cubic

/-- The solution of `x' = -x³` from `x`: `x / √(1 + 2x² t)`. -/
noncomputable def cubicFlow (t x : ℝ) : ℝ := x / Real.sqrt (1 + 2 * x ^ 2 * t)

/-- `cubicFlow` solves `x' = -x³` for `t ≥ 0`. -/
theorem cubic_solves (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun u => cubicFlow u x) (-(cubicFlow t x) ^ 3) t := by
  have hs : 0 < 1 + 2 * x ^ 2 * t := by nlinarith [mul_nonneg (sq_nonneg x) ht]
  have hr : 0 < Real.sqrt (1 + 2 * x ^ 2 * t) := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun u : ℝ => 1 + 2 * x ^ 2 * u) (2 * x ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * x ^ 2)).const_add 1
  have h2 := ((h1.sqrt hs.ne').inv hr.ne').const_mul x
  have hsq : Real.sqrt (1 + 2 * x ^ 2 * t) ^ 2 = 1 + 2 * x ^ 2 * t := Real.sq_sqrt hs.le
  have h3 : HasDerivAt (fun u => cubicFlow u x)
      (x * (-(2 * x ^ 2 / (2 * Real.sqrt (1 + 2 * x ^ 2 * t)))
        / Real.sqrt (1 + 2 * x ^ 2 * t) ^ 2)) t := by
    simpa [cubicFlow, div_eq_mul_inv] using h2
  refine h3.congr_deriv ?_
  unfold cubicFlow
  generalize Real.sqrt (1 + 2 * x ^ 2 * t) = r at hr
  field_simp

/-- `x' = -x³`: the origin is stable, although the linear part is zero. -/
theorem cubic_stable : IsStable cubicFlow := by
  refine stable_of_norm_le _ 1 one_pos (fun x t ht => ?_)
  have hs : 1 ≤ Real.sqrt (1 + 2 * x ^ 2 * t) := by
    exact Real.one_le_sqrt.mpr (by nlinarith [mul_nonneg (sq_nonneg x) ht])
  rw [one_mul, cubicFlow, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (norm_nonneg x) hs

/-- `x' = -x³`: the origin is asymptotically stable, with the slow decay `1/√(2t)`. -/
theorem cubic_asymptotically_stable : IsAsymptoticallyStable cubicFlow := by
  refine ⟨cubic_stable, 1, one_pos, fun x _ => ?_⟩
  by_cases hx : x = 0
  · simp [cubicFlow, hx]
  · have hpos : 0 < 2 * x ^ 2 := by positivity
    have h1 : Tendsto (fun t : ℝ => 1 + 2 * x ^ 2 * t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hpos)
    exact (Real.tendsto_sqrt_atTop.comp h1).const_div_atTop x

/-- Along `x' = -x³` the function `V = x²` has the derivative `-2x⁴ ≤ 0`. -/
theorem cubic_minus_V (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (-(x t) ^ 3) t) :
    HasDerivAt (fun u => x u ^ 2) (-2 * x t ^ 4) t ∧ -2 * x t ^ 4 ≤ 0 := by
  refine ⟨(hx.pow 2).congr_deriv (by ring), ?_⟩
  nlinarith [sq_nonneg (x t ^ 2)]

/-- Along `x' = x³` the same function has the derivative `2x⁴ ≥ 0`: it grows. -/
theorem cubic_plus_V (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x ((x t) ^ 3) t) :
    HasDerivAt (fun u => x u ^ 2) (2 * x t ^ 4) t ∧ 0 ≤ 2 * x t ^ 4 := by
  refine ⟨(hx.pow 2).congr_deriv (by ring), ?_⟩
  nlinarith [sq_nonneg (x t ^ 2)]

/-- `x / √(1 - 2x² t)` solves `x' = x³` as long as `2x² t < 1`. -/
theorem cubic_plus_solves (x t : ℝ) (ht : 2 * x ^ 2 * t < 1) :
    HasDerivAt (fun u => x / Real.sqrt (1 - 2 * x ^ 2 * u))
      ((x / Real.sqrt (1 - 2 * x ^ 2 * t)) ^ 3) t := by
  have hs : 0 < 1 - 2 * x ^ 2 * t := by linarith
  have hr : 0 < Real.sqrt (1 - 2 * x ^ 2 * t) := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun u : ℝ => 1 - 2 * x ^ 2 * u) (-(2 * x ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * x ^ 2)).const_sub 1
  have h2 := ((h1.sqrt hs.ne').inv hr.ne').const_mul x
  have hsq : Real.sqrt (1 - 2 * x ^ 2 * t) ^ 2 = 1 - 2 * x ^ 2 * t := Real.sq_sqrt hs.le
  have h3 : HasDerivAt (fun u => x / Real.sqrt (1 - 2 * x ^ 2 * u))
      (x * (-(-(2 * x ^ 2) / (2 * Real.sqrt (1 - 2 * x ^ 2 * t)))
        / Real.sqrt (1 - 2 * x ^ 2 * t) ^ 2)) t := by
    simpa [div_eq_mul_inv] using h2
  refine h3.congr_deriv ?_
  generalize Real.sqrt (1 - 2 * x ^ 2 * t) = r at hr
  field_simp

/-- The solution of `x' = x³` from `x ≠ 0` doubles at the time `3/(8x²)`; the solution of
`x' = -x³` halves at the time `3/(2x²)`. -/
theorem cubic_times (x : ℝ) (hx : x ≠ 0) :
    x / Real.sqrt (1 - 2 * x ^ 2 * (3 / (8 * x ^ 2))) = 2 * x ∧
    cubicFlow (3 / (2 * x ^ 2)) x = x / 2 := by
  have h2 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1/4:ℝ) = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · have e : 1 - 2 * x ^ 2 * (3 / (8 * x ^ 2)) = 1 / 4 := by field_simp; norm_num
    rw [e, h4]; ring
  · have e : 1 + 2 * x ^ 2 * (3 / (2 * x ^ 2)) = 4 := by field_simp; norm_num
    rw [cubicFlow, e, h2]

end Cubic

/-! ## Energy as a Lyapunov function -/

section Energy

/-- **Energy along a motion with friction.** For `x' = v`, `v' = -U'(x) - b v` the energy
`v²/2 + U(x)` has the derivative `-b v²`. -/
theorem energy_derivative (U U' : ℝ → ℝ) (hU : ∀ s, HasDerivAt U (U' s) s) (b : ℝ)
    (x v : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-U' (x t) - b * v t) t) :
    HasDerivAt (fun u => v u ^ 2 / 2 + U (x u)) (-b * v t ^ 2) t := by
  have h1 := ((hv.pow 2).div_const 2).add ((hU (x t)).comp t hx)
  exact h1.congr_deriv (by ring)

/-- Without friction the energy is constant. -/
theorem energy_conserved (U U' : ℝ → ℝ) (hU : ∀ s, HasDerivAt U (U' s) s)
    (x v : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-U' (x t)) t)
    (t : ℝ) : v t ^ 2 / 2 + U (x t) = v 0 ^ 2 / 2 + U (x 0) := by
  have hE : ∀ s, HasDerivAt (fun u => v u ^ 2 / 2 + U (x u)) 0 s := fun s => by
    have h := energy_derivative U U' hU 0 x v s (hx s) (by simpa using hv s)
    simpa using h
  exact is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0

/-- With friction `b ≥ 0` the energy does not grow. -/
theorem energy_nonincreasing (U U' : ℝ → ℝ) (hU : ∀ s, HasDerivAt U (U' s) s) (b : ℝ)
    (hb : 0 ≤ b) (x v : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-U' (x t) - b * v t) t) {t : ℝ} (ht : 0 ≤ t) :
    v t ^ 2 / 2 + U (x t) ≤ v 0 ^ 2 / 2 + U (x 0) :=
  lyapunov_nonincreasing (fun u => v u ^ 2 / 2 + U (x u)) (fun u => -b * v u ^ 2)
    (fun u => energy_derivative U U' hU b x v u (hx u) (hv u))
    (fun u _ => by nlinarith [sq_nonneg (v u)]) ht

/-- **The pendulum.** With `θ' = ω`, `ω' = -k sin θ - b ω` (`k = g/l`), the energy
`ω²/2 + k (1 - cos θ)` has the derivative `-b ω²`. -/
theorem pendulum_energy (k b : ℝ) (θ ω : ℝ → ℝ) (t : ℝ)
    (hθ : HasDerivAt θ (ω t) t)
    (hω : HasDerivAt ω (-(k * Real.sin (θ t)) - b * ω t) t) :
    HasDerivAt (fun u => ω u ^ 2 / 2 + k * (1 - Real.cos (θ u)))
      (-b * ω t ^ 2) t :=
  energy_derivative (fun s => k * (1 - Real.cos s)) (fun s => k * Real.sin s)
    (fun s => by simpa using ((Real.hasDerivAt_cos s).const_sub 1).const_mul k) b θ ω t hθ hω

/-- The frictionless pendulum keeps its energy. -/
theorem pendulum_conserved (k : ℝ) (θ ω : ℝ → ℝ) (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (-(k * Real.sin (θ t))) t) (t : ℝ) :
    ω t ^ 2 / 2 + k * (1 - Real.cos (θ t)) = ω 0 ^ 2 / 2 + k * (1 - Real.cos (θ 0)) :=
  energy_conserved (fun s => k * (1 - Real.cos s)) (fun s => k * Real.sin s)
    (fun s => by simpa using ((Real.hasDerivAt_cos s).const_sub 1).const_mul k) θ ω hθ hω t

/-- **A pendulum below the energy of the top never reaches the top.** With friction `b ≥ 0` and
`k > 0`: if the energy at the start is below `2k`, then `cos θ(t) > -1` and
`1 - cos θ(t) ≤ E(0)/k` for every `t ≥ 0`. -/
theorem pendulum_trapped (k b : ℝ) (hk : 0 < k) (hb : 0 ≤ b) (θ ω : ℝ → ℝ)
    (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (-(k * Real.sin (θ t)) - b * ω t) t)
    (hE : ω 0 ^ 2 / 2 + k * (1 - Real.cos (θ 0)) < 2 * k) {t : ℝ} (ht : 0 ≤ t) :
    -1 < Real.cos (θ t) ∧
      1 - Real.cos (θ t) ≤ (ω 0 ^ 2 / 2 + k * (1 - Real.cos (θ 0))) / k := by
  have h := energy_nonincreasing (fun s => k * (1 - Real.cos s)) (fun s => k * Real.sin s)
    (fun s => by simpa using ((Real.hasDerivAt_cos s).const_sub 1).const_mul k) b hb θ ω hθ hω ht
  have h2 : k * (1 - Real.cos (θ t)) ≤ ω 0 ^ 2 / 2 + k * (1 - Real.cos (θ 0)) := by
    nlinarith [sq_nonneg (ω t)]
  refine ⟨?_, by rw [le_div_iff₀ hk]; linarith⟩
  by_contra hcos
  push Not at hcos
  nlinarith

end Energy

/-! ## The pendulum linearized, and Lyapunov exponents -/

section Exponents
open Matrix
open scoped Matrix.Norms.Operator

/-- The bottom of the pendulum, `x'' = -k² x`: a centre with the frequency `k`. -/
theorem pendulum_bottom_exp (k : ℝ) (hk : k ≠ 0) (t : ℝ) :
    exp (t • !![(0:ℝ), 1; -k ^ 2, 0]) =
      !![Real.cos (k * t), Real.sin (k * t) / k; -k ^ 2 * (Real.sin (k * t) / k), Real.cos (k * t)] :=
  MatrixExp.exp_jacobi (k ^ 2) (fun t => Real.cos (k * t)) (fun t => Real.sin (k * t) / k)
    (fun t => ((((hasDerivAt_id t).const_mul k).sin).div_const k).congr_deriv (by
      simp only [id, mul_one]; field_simp))
    (fun t => (((hasDerivAt_id t).const_mul k).cos).congr_deriv (by
      simp only [id, mul_one]; field_simp))
    (by simp) (by simp) t

/-- The top of the pendulum, `x'' = k² x`: a saddle, with `cosh` and `sinh` of `k t`. -/
theorem pendulum_top_exp (k : ℝ) (hk : k ≠ 0) (t : ℝ) :
    exp (t • !![(0:ℝ), 1; k ^ 2, 0]) =
      !![Real.cosh (k * t), Real.sinh (k * t) / k; k ^ 2 * (Real.sinh (k * t) / k), Real.cosh (k * t)] := by
  have h := MatrixExp.exp_jacobi (-(k ^ 2)) (fun t => Real.cosh (k * t))
    (fun t => Real.sinh (k * t) / k)
    (fun t => ((((hasDerivAt_id t).const_mul k).sinh).div_const k).congr_deriv (by
      simp only [id, mul_one]; field_simp))
    (fun t => (((hasDerivAt_id t).const_mul k).cosh).congr_deriv (by
      simp only [id, mul_one]; field_simp))
    (by simp) (by simp) t
  simpa using h

/-- Leaving the top: the deviation `(d, k d)` along the unstable direction becomes
`e^{kt} (d, k d)`. The rate `k = √(g/l)` is the Lyapunov exponent. -/
theorem pendulum_top_separation (k : ℝ) (hk : k ≠ 0) (t d : ℝ) :
    exp (t • !![(0:ℝ), 1; k ^ 2, 0]) *ᵥ ![d, k * d]
      = ![Real.exp (k * t) * d, Real.exp (k * t) * (k * d)] := by
  rw [pendulum_top_exp k hk]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    rw [Real.cosh_eq, Real.sinh_eq] <;> field_simp <;> ring

/-- The pendulum with friction at the bottom: trace `-b`, determinant `k²`. -/
theorem pendulum_friction_trace_det (k b : ℝ) :
    (!![(0:ℝ), 1; -k ^ 2, -b]).trace = -b ∧ (!![(0:ℝ), 1; -k ^ 2, -b]).det = k ^ 2 := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- The rate of separation read back from the growth: `ln(e^{λt} d / d) / t = λ`. -/
theorem exponent_of_growth (lam t d : ℝ) (ht : t ≠ 0) (hd : d ≠ 0) :
    Real.log (Real.exp (lam * t) * d / d) / t = lam := by
  rw [mul_div_assoc, div_self hd, mul_one, Real.log_exp]
  field_simp

/-- **Bridge to lesson `ehg_exponential_map_curvatures`, `K = -1`.** The Jacobi field `sinh` (`jacobi_hyperbolic`) has the
Lyapunov exponent `1`: `ln(sinh t)/t → 1`. Neighbouring geodesics of the hyperbolic plane
separate like `e^{t}`. -/
theorem jacobi_hyperbolic_exponent :
    (∀ t : ℝ, deriv (deriv Real.sinh) t - Real.sinh t = 0) ∧
    Tendsto (fun t : ℝ => Real.log (Real.sinh t) / t) atTop (𝓝 1) := by
  refine ⟨jacobi_hyperbolic, ?_⟩
  have hlow : Tendsto (fun t : ℝ => 1 - Real.log 4 / t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := Real.log 4)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos : 0 < t := by linarith
    have he : Real.exp (-t) ≤ Real.exp t / 2 := by
      have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      have h2 : 2 ≤ Real.exp t := by
        have := Real.add_one_le_exp t; linarith
      have h3 := Real.exp_pos (-t)
      nlinarith
    have hs : Real.exp t / 4 ≤ Real.sinh t := by rw [Real.sinh_eq]; linarith
    have hl : t - Real.log 4 ≤ Real.log (Real.sinh t) := by
      have := Real.log_le_log (by positivity) hs
      rwa [Real.log_div (Real.exp_pos t).ne' (by norm_num), Real.log_exp] at this
    rw [le_div_iff₀ hpos]
    have e : (1 - Real.log 4 / t) * t = t - Real.log 4 := by field_simp
    rw [e]; exact hl
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos : 0 < t := by linarith
    have hs0 : 0 < Real.sinh t := Real.sinh_pos_iff.mpr hpos
    have hs : Real.sinh t ≤ Real.exp t := by
      rw [Real.sinh_eq]; have := Real.exp_pos t; have := Real.exp_pos (-t); linarith
    have hl : Real.log (Real.sinh t) ≤ t := by
      have := Real.log_le_log hs0 hs
      rwa [Real.log_exp] at this
    rw [div_le_one hpos]; exact hl

/-- **Bridge to lesson `ehg_exponential_map_curvatures`, `K = 1`.** The Jacobi field `sin` (`jacobi_sphere`) stays bounded:
neighbouring geodesics of the sphere do not separate. -/
theorem jacobi_sphere_bounded (t : ℝ) :
    deriv (deriv Real.sin) t + Real.sin t = 0 ∧ |Real.sin t| ≤ 1 :=
  ⟨jacobi_sphere t, Real.abs_sin_le_one t⟩

/-- Curvature `K = -k²`: the Jacobi field `sinh(kt)/k` solves `J'' - k² J = 0` and is the corner
entry of the saddle `!![0, 1; k², 0]`; the exponent is `k = √(-K)`. -/
theorem jacobi_negative (k : ℝ) (hk : k ≠ 0) (t : ℝ) :
    exp (t • !![(0:ℝ), 1; k ^ 2, 0]) 0 1 = Real.sinh (k * t) / k ∧
    HasDerivAt (fun u : ℝ => Real.sinh (k * u) / k) (Real.cosh (k * t)) t ∧
    HasDerivAt (fun u : ℝ => Real.cosh (k * u)) (k ^ 2 * (Real.sinh (k * t) / k)) t := by
  refine ⟨by rw [pendulum_top_exp k hk]; simp, ?_, ?_⟩
  · exact ((((hasDerivAt_id t).const_mul k).sinh).div_const k).congr_deriv (by
      simp only [id, mul_one]; field_simp)
  · exact (((hasDerivAt_id t).const_mul k).cosh).congr_deriv (by
      simp only [id, mul_one]; field_simp)

end Exponents

/-! ## The numbers of lesson `lyapunov_stability` -/

section Numbers

/-- A pendulum of the length `1` m: `3.13 < √9.81 < 3.14` per second. -/
theorem sqrt_g : (3.13 : ℝ) < Real.sqrt 9.81 ∧ Real.sqrt 9.81 < 3.14 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The deviation from the top doubles every `ln 2 / √9.81` seconds, between `0.22` and `0.222`. -/
theorem doubling_time :
    (0.22 : ℝ) < Real.log 2 / Real.sqrt 9.81 ∧ Real.log 2 / Real.sqrt 9.81 < 0.222 := by
  obtain ⟨h1, h2⟩ := sqrt_g
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hpos : (0:ℝ) < Real.sqrt 9.81 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- The energy of the top for `l = 1` m is `2 · 9.81 = 19.62`; the speed at the bottom that just
reaches it is `2√9.81`, between `6.26` and `6.28` radians per second. -/
theorem escape_speed :
    (2 * Real.sqrt 9.81) ^ 2 / 2 = 2 * 9.81 ∧
    (6.26 : ℝ) < 2 * Real.sqrt 9.81 ∧ 2 * Real.sqrt 9.81 < 6.28 := by
  obtain ⟨h1, h2⟩ := sqrt_g
  refine ⟨?_, by linarith, by linarith⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- A push of `3` radians per second at the bottom, `k = 9.81`: the energy is `4.5`, and the
swing stays where `1 - cos θ ≤ 4.5/9.81 < 0.459`. -/
theorem swing_bound : (3 : ℝ) ^ 2 / 2 = 4.5 ∧ (4.5 : ℝ) / 9.81 < 0.459 ∧ (4.5 : ℝ) < 2 * 9.81 := by
  norm_num

/-- Friction `b = 0.5` per second at the bottom of the pendulum with `k² = 9.81`: the discriminant
`b² - 4k²` is negative (a spiral), and the frequency `√(9.81 - 0.0625)` is between `3.12` and
`3.13`. -/
theorem friction_spiral :
    (0.5 : ℝ) ^ 2 - 4 * 9.81 < 0 ∧
    (3.12 : ℝ) < Real.sqrt (9.81 - 0.5 ^ 2 / 4) ∧ Real.sqrt (9.81 - 0.5 ^ 2 / 4) < 3.13 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Numbers

end Stability
