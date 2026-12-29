import Mathlib
import SpaceLean.MatrixExp
import SpaceLean.Comparison
import SpaceLean.QMFoundations

/-!
# Path integrals, semiclassics and resonances (lesson `qm_paths_semiclassics`)

A guided reading of Gustafson & Sigal, *Mathematical Concepts of Quantum Mechanics*, book chapters
15–17. The path integral itself, the stationary phase theorem with its remainder, functional
determinants and complex scaling of Schrödinger operators are not in Mathlib; this file checks what
has an exact statement next to them.

* §1: the telescoping identity and the bound of the proof of Trotter's formula, the formula in the
  commuting case and in a solvable example (the Heisenberg algebra) with its exact error `1/(2n)`,
  Strang's splitting, the sliced free action, the midpoint rule.
* §2: the Fresnel integral as the limit of Gaussian integrals, Laplace's method on a Gaussian,
  Stirling's phase, the ratio of determinants of the oscillator as Euler's product, zeta
  regularization for finitely many eigenvalues, the Jacobi field `sin(ωs)/ω`, the action of the
  oscillator (endpoint derivatives, Van Vleck factor, Hamilton–Jacobi, the integral of the
  Lagrangian), the Mehler kernel as a solution of the Schrödinger equation, the resolvent as a
  Laplace transform on one eigenvalue, Legendre duality.
* §3: the Bohr–Sommerfeld condition as the pole of a geometric series, the lap integral of the
  oscillator `2πE/ω`, the free energy tending to the ground-state energy, the zero-point term, the
  eikonal equation on the line, the algebraic step of Jacobi's theorem.
* §4: dilations on the line (unitarity, the Laplacian, Coulomb's homogeneity), the rotation of the
  half-line, resolvents and traces under conjugation for matrices, the Breit–Wigner shape, the toy
  integral and its continuation to `λ < 0` for every admissible `θ`.
* §5: the cubic well, its bounce `a/cosh²(Ωs/2)` with zero Euclidean energy, the action
  `8Ωa²/15`, the zero mode, the virial identity, the crossover period, the sum over orbit words.

Not formalized (absent from Mathlib): the Trotter formula for unbounded operators and in the strong
topology, the stationary phase theorem (Thm 16.1) and the Morse lemma, Gelfand–Yaglom's formula,
Morse's index theorem, Sturm–Liouville oscillation theory, Jacobi's theorem on geodesics,
dilation analyticity and the Aguilar–Balslev–Combes theory, Wiener measure.
-/

open Filter Topology
open scoped Real
open Complex (I)

namespace QMSemiclassics

local notation "cexp" => Complex.exp

/-! ## §1. The path integral: Trotter's formula and time slicing -/

section Trotter
open NormedSpace

/-- **§1.E, the telescoping identity** of the proof of Trotter's formula, in any ring:
`Sⁿ - Tⁿ = Σ_{k<n} Tᵏ (S - T) S^{n-k-1}`. -/
theorem telescoping {R : Type*} [Ring R] (S T : R) (n : ℕ) :
    S ^ n - T ^ n = ∑ k ∈ Finset.range n, T ^ k * (S - T) * S ^ (n - k - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : ∀ k ∈ Finset.range n, T ^ k * (S - T) * S ^ (n + 1 - k - 1)
        = (T ^ k * (S - T) * S ^ (n - k - 1)) * S := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have e : n + 1 - k - 1 = (n - k - 1) + 1 := by omega
      rw [e, pow_succ, mul_assoc (T ^ k * (S - T))]
    have e : n + 1 - n - 1 = 0 := by omega
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← ih, e, pow_zero, mul_one, pow_succ, pow_succ,
      sub_mul, mul_sub]
    abel

/-- **§1.E, local error times the number of steps.** In a normed ring, if `‖S‖ ≤ c` and `‖T‖ ≤ c`
then `‖Sⁿ - Tⁿ‖ ≤ n c^{n-1} ‖S - T‖`: a local error `O(1/n²)` over `n` steps gives a global
error `O(1/n)`. -/
theorem telescoping_bound {R : Type*} [NormedRing R] [NormOneClass R] (S T : R) (c : ℝ)
    (hS : ‖S‖ ≤ c) (hT : ‖T‖ ≤ c) (n : ℕ) :
    ‖S ^ n - T ^ n‖ ≤ n * c ^ (n - 1) * ‖S - T‖ := by
  rw [telescoping]
  calc ‖∑ k ∈ Finset.range n, T ^ k * (S - T) * S ^ (n - k - 1)‖
      ≤ ∑ k ∈ Finset.range n, c ^ (n - 1) * ‖S - T‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hk' := Finset.mem_range.1 hk
        calc ‖T ^ k * (S - T) * S ^ (n - k - 1)‖
            ≤ ‖T ^ k‖ * ‖S - T‖ * ‖S ^ (n - k - 1)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ c ^ k * ‖S - T‖ * c ^ (n - k - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hT _)) (norm_nonneg _))
                ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hS _)) (norm_nonneg _)
                (mul_nonneg (pow_nonneg ((norm_nonneg T).trans hT) _) (norm_nonneg _))
          _ = c ^ (n - 1) * ‖S - T‖ := by
              have e : n - 1 = k + (n - k - 1) := by omega
              rw [e, pow_add]; ring
    _ = n * c ^ (n - 1) * ‖S - T‖ := by simp [mul_assoc]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **§1.E, the sanity check of Trotter's formula.** If `A` and `B` commute (elements of a real
Banach algebra, for instance matrices), the product formula is exact for every number of slices:
`(e^{A/n} e^{B/n})ⁿ = e^{A+B}`. From Mathlib's `NormedSpace.exp_add_of_commute`. -/
theorem trotter_commute (A B : 𝔸) (h : Commute A B) (n : ℕ) (hn : n ≠ 0) :
    (exp ((1 / n : ℝ) • A) * exp ((1 / n : ℝ) • B)) ^ n = exp (A + B) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hc : Commute ((1 / n : ℝ) • A) ((1 / n : ℝ) • B) := (h.smul_left _).smul_right _
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← exp_add_of_commute hc, ← exp_nsmul, ← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_one_div_cancel hn', one_smul]

/-- The free flight of the solvable example: the generator `X` of the Heisenberg algebra. -/
def hX : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The kick of the solvable example: the generator `Y` of the Heisenberg algebra. -/
def hY : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]

private theorem smul_hX (s : ℝ) : s • hX = !![0, s, 0; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hX]

private theorem smul_hY (s : ℝ) : s • hY = !![0, 0, 0; 0, 0, s; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hY]

private theorem smul_hXY (s : ℝ) : s • (hX + hY) = !![0, s, 0; 0, 0, s; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hX, hY]

/-- Powers in the Heisenberg group. -/
theorem heisenberg_pow (a b c : ℝ) (n : ℕ) :
    (!![1, a, c; 0, 1, b; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) ^ n
      = !![1, n * a, n * c + n * (n - 1) / 2 * (a * b); 0, 1, n * b; 0, 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **§1.E, the commutator is the local error.** For the two generators of the Heisenberg algebra
the Taylor expansion of the proof stops after its first term:
`e^{(X+Y)/n} - e^{X/n} e^{Y/n} = -[X, Y] / (2n²)` exactly. -/
theorem trotter_local_error (n : ℕ) (hn : n ≠ 0) :
    exp ((1 / n : ℝ) • (hX + hY)) - exp ((1 / n : ℝ) • hX) * exp ((1 / n : ℝ) • hY)
      = (-(1 / (2 * (n : ℝ) ^ 2))) • (hX * hY - hY * hX) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [smul_hX, smul_hY, smul_hXY, MatrixExp.exp_heisenberg, MatrixExp.exp_heisenberg,
    MatrixExp.exp_heisenberg]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hX, hY]
  field_simp
  ring

/-- **§1.E, Trotter's formula in a solvable example, with its error `O(1/n)`.** For the generators
`X`, `Y` of the Heisenberg algebra, `(e^{X/n} e^{Y/n})ⁿ` differs from `e^{X+Y}` only in the corner,
by exactly `1/(2n)`: the corner is `1/2 + 1/(2n)` against `1/2`. -/
theorem trotter_heisenberg (n : ℕ) (hn : n ≠ 0) :
    (exp ((1 / n : ℝ) • hX) * exp ((1 / n : ℝ) • hY)) ^ n
        = !![1, 1, 1 / 2 + 1 / (2 * (n : ℝ)); 0, 1, 1; 0, 0, 1] ∧
      exp (hX + hY) = !![1, 1, 1 / 2; 0, 1, 1; 0, 0, 1] := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  constructor
  · have hp : exp ((1 / n : ℝ) • hX) * exp ((1 / n : ℝ) • hY)
        = !![1, 1 / (n : ℝ), 1 / (n : ℝ) ^ 2; 0, 1, 1 / (n : ℝ); 0, 0, 1] := by
      rw [smul_hX, smul_hY, MatrixExp.exp_heisenberg, MatrixExp.exp_heisenberg]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      field_simp
    rw [hp, heisenberg_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      ring
    · field_simp
  · have h := smul_hXY 1
    rw [one_smul] at h
    rw [h, MatrixExp.exp_heisenberg]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **§1.E, Strang's symmetric splitting.** In the same example the symmetric product
`e^{X/2n} e^{Y/n} e^{X/2n}` has no error at all: its `n`-th power is `e^{X+Y}` for every `n`. -/
theorem strang_heisenberg (n : ℕ) (hn : n ≠ 0) :
    (exp ((1 / (2 * n) : ℝ) • hX) * exp ((1 / n : ℝ) • hY) * exp ((1 / (2 * n) : ℝ) • hX)) ^ n
      = exp (hX + hY) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hp : exp ((1 / (2 * n) : ℝ) • hX) * exp ((1 / n : ℝ) • hY) * exp ((1 / (2 * n) : ℝ) • hX)
      = !![1, 1 / (n : ℝ), 1 / (2 * (n : ℝ) ^ 2); 0, 1, 1 / (n : ℝ); 0, 0, 1] := by
    rw [smul_hX, smul_hY, MatrixExp.exp_heisenberg, MatrixExp.exp_heisenberg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · field_simp
      ring
    · field_simp
  rw [hp, heisenberg_pow, (trotter_heisenberg n hn).2]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · field_simp
  · field_simp
    ring
  · field_simp

end Trotter

section Slicing

/-- **§1.B, composing two free flights.** For the free action `S(x, y, t) = m (y - x)² / (2t)`,
the action through an intermediate point `z` exceeds the direct one by a square:
`S(x,z,s) + S(z,y,t) - S(x,y,s+t) = m ((s+t) z - t x - s y)² / (2 s t (s+t))`. -/
theorem free_action_compose {m s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s + t ≠ 0)
    (x y z : ℝ) :
    m * (z - x) ^ 2 / (2 * s) + m * (y - z) ^ 2 / (2 * t) - m * (y - x) ^ 2 / (2 * (s + t))
      = m * ((s + t) * z - t * x - s * y) ^ 2 / (2 * s * t * (s + t)) := by
  field_simp
  ring

/-- **§1.B, the straight line is the cheapest broken line.** For `m, s, t > 0` the direct free
action is at most the action through any intermediate point, with equality on the straight line
`z = x + (y - x) s / (s + t)`. -/
theorem free_action_min {m s t : ℝ} (hm : 0 < m) (hs : 0 < s) (ht : 0 < t) (x y z : ℝ) :
    m * (y - x) ^ 2 / (2 * (s + t)) ≤ m * (z - x) ^ 2 / (2 * s) + m * (y - z) ^ 2 / (2 * t) ∧
      m * (y - x) ^ 2 / (2 * (s + t))
        = m * (x + (y - x) * s / (s + t) - x) ^ 2 / (2 * s)
          + m * (y - (x + (y - x) * s / (s + t))) ^ 2 / (2 * t) := by
  have hst : s + t ≠ 0 := by positivity
  constructor
  · have h := free_action_compose (m := m) hs.ne' ht.ne' hst x y z
    have h2 : 0 ≤ m * ((s + t) * z - t * x - s * y) ^ 2 / (2 * s * t * (s + t)) := by positivity
    linarith
  · field_simp
    ring

/-- **§1.B, Step 4: the sliced action of the straight polygon.** With `V = 0` and the vertices
`x_k = x + (y - x) k / n` the Riemann sum `S_n` equals the free action `m (y - x)² / (2t)` for
every number of slices. -/
theorem polygon_free_action {m t : ℝ} (ht : t ≠ 0) (x y : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ Finset.range n,
        m / 2 * ((x + (y - x) * ((k + 1 : ℕ) : ℝ) / n) - (x + (y - x) * (k : ℝ) / n)) ^ 2
          / (t / n) ^ 2 * (t / n)
      = m * (y - x) ^ 2 / (2 * t) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h : ∀ k ∈ Finset.range n,
      m / 2 * ((x + (y - x) * ((k + 1 : ℕ) : ℝ) / n) - (x + (y - x) * (k : ℝ) / n)) ^ 2
          / (t / n) ^ 2 * (t / n) = m * (y - x) ^ 2 / (2 * t) / n := by
    intro k _
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **§1.D, the midpoint rule.** For the vector potential `A(x) = c x` on the line, the midpoint
sum over any broken path is the exact integral `c (x_n² - x_0²) / 2`, whatever the vertices. -/
theorem midpoint_exact (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, c * ((x k + x (k + 1)) / 2) * (x (k + 1) - x k)
      = c / 2 * (x n ^ 2 - x 0 ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **§1.D, the endpoint rules disagree.** For `A(x) = c x` the right-endpoint sum minus the
left-endpoint sum is `c Σ (Δx)²`, which does not vanish for rough paths. -/
theorem endpoint_rules (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, c * x (k + 1) * (x (k + 1) - x k)
        - ∑ k ∈ Finset.range n, c * x k * (x (k + 1) - x k)
      = c * ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end Slicing

/-! ## §2. Stationary phase, the semiclassical propagator, determinants, the oscillator -/

section StationaryPhase

/-- **§2.A, the small parameter in the book's sanity check.** For a potential of size
`g = 100 m e⁴/ħ²` varying on the Bohr radius `L = ħ²/(m e²)`, the dimensionless number
`ħ / (L √(m g))` is `1/10`. -/
theorem semiclassical_parameter {ħ m e : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : 0 < e) :
    ħ / (ħ ^ 2 / (m * e ^ 2) * √(m * (100 * m * e ^ 4 / ħ ^ 2))) = 1 / 10 := by
  have h : m * (100 * m * e ^ 4 / ħ ^ 2) = (10 * m * e ^ 2 / ħ) ^ 2 := by field_simp; ring
  rw [h, Real.sqrt_sq (by positivity)]
  field_simp

/-- **§2.B, part (1) of the stationary phase theorem, the operator of the integration by parts**
(on the line): where `S' ≠ 0`, `L = (ħ/i) (1/S') d/dx` reproduces the oscillating exponential,
`L e^{iS/ħ} = e^{iS/ħ}`. -/
theorem stationary_operator {S : ℝ → ℝ} {S' x ħ : ℝ} (hS : HasDerivAt S S' x) (hS' : S' ≠ 0)
    (hħ : ħ ≠ 0) :
    HasDerivAt (fun y : ℝ => cexp (I * S y / ħ)) (I * S' / ħ * cexp (I * S x / ħ)) x ∧
      (ħ : ℂ) / I * (1 / S') * (I * S' / ħ * cexp (I * S x / ħ)) = cexp (I * S x / ħ) := by
  constructor
  · have h2 : HasDerivAt (fun y : ℝ => I * (S y : ℂ) / ħ) (I * S' / ħ) x :=
      (hS.ofReal_comp.const_mul I).div_const _
    convert h2.cexp using 1
    ring
  · have h1 : (S' : ℂ) ≠ 0 := by exact_mod_cast hS'
    have h2 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    field_simp [Complex.I_ne_zero]

private theorem sqrt_eq_exp_half_log {r : ℝ} (hr : 0 < r) : √r = Real.exp (Real.log r / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  ring_nf

/-- The principal square root of a positive multiple: `(r u)^{1/2} = √r e^{(log u)/2}`. -/
theorem cpow_half_pos_mul {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ≠ 0) :
    ((r : ℂ) * u) ^ (1 / 2 : ℂ) = (√r : ℂ) * cexp (Complex.log u / 2) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hu), Complex.log_ofReal_mul hr hu,
    sqrt_eq_exp_half_log hr, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **§2.B, the Gaussian with a complex quadratic phase** (Mathlib's `integral_gaussian_complex`):
for `ε > 0` and real `μ`, `∫ e^{-(ε - iμ) x²/2} dx = (2π/(ε - iμ))^{1/2}` with the principal
root. At `ε = 0` this is the Fresnel integral `∫ e^{iμx²/2} dx`. -/
theorem fresnel_regularized (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, cexp (-(((ε : ℂ) - I * μ) / 2) * (x : ℂ) ^ 2)
      = ((2 * π : ℂ) / (ε - I * μ)) ^ (1 / 2 : ℂ) := by
  have hb : 0 < (((ε : ℂ) - I * μ) / 2).re := by
    simp
    exact hε
  have hne : (ε : ℂ) - I * μ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hε.ne' this
  rw [integral_gaussian_complex hb]
  congr 1
  field_simp

/-- **§2.B, the value of the Fresnel factor.** The principal root of `2π/(-iμ)` is
`√(2π/|μ|) e^{±iπ/4}`, with the sign of `μ`: each eigen-direction of the Hessian with the
eigenvalue `μ` contributes this factor. -/
theorem fresnel_value {μ : ℝ} (hμ : μ ≠ 0) :
    ((2 * π : ℂ) / (-(I * μ))) ^ (1 / 2 : ℂ)
      = (√(2 * π / |μ|) : ℂ) * cexp (I * π / 4 * (μ / |μ|)) := by
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hne : -(I * (μ : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hμ')
  rcases lt_or_gt_of_ne hμ with h | h
  · have e : (2 * π : ℂ) / (-(I * μ)) = ((2 * π / |μ| : ℝ) : ℂ) * (-I) := by
      rw [abs_of_neg h, div_eq_iff hne]
      push_cast
      rw [show (2 * (π : ℂ) / -(μ : ℂ)) * -I * -(I * μ) = (2 * (π : ℂ) / -(μ : ℂ)) * (I * I) * μ by
        ring, Complex.I_mul_I]
      field_simp
    have e2 : (μ : ℂ) / ((|μ| : ℝ) : ℂ) = -1 := by
      rw [abs_of_neg h]
      push_cast
      field_simp
    rw [e, cpow_half_pos_mul (by positivity) (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I,
      e2]
    congr 2
    ring
  · have e : (2 * π : ℂ) / (-(I * μ)) = ((2 * π / |μ| : ℝ) : ℂ) * I := by
      rw [abs_of_pos h, div_eq_iff hne]
      push_cast
      rw [show (2 * (π : ℂ) / (μ : ℂ)) * I * -(I * μ) = -((2 * (π : ℂ) / (μ : ℂ)) * (I * I) * μ) by
        ring, Complex.I_mul_I]
      field_simp
    have e2 : (μ : ℂ) / ((|μ| : ℝ) : ℂ) = 1 := by
      rw [abs_of_pos h]
      field_simp
    rw [e, cpow_half_pos_mul (by positivity) Complex.I_ne_zero, Complex.log_I, e2]
    congr 2
    ring

/-- **§2.B, the Fresnel integral as a limit of convergent Gaussians.** For `μ ≠ 0`,
`lim_{ε→0⁺} ∫ e^{iμx²/2 - εx²/2} dx = √(2π/|μ|) e^{iπ sgn(μ)/4}`: the one-dimensional case of
the lesson's Fresnel formula, obtained as the lesson says by continuing the Gaussian integral. -/
theorem fresnel_limit {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (-(((ε : ℂ) - I * μ) / 2) * (x : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 ((√(2 * π / |μ|) : ℂ) * cexp (I * π / 4 * (μ / |μ|)))) := by
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hne : -(I * (μ : ℂ)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hμ')
  have hmem : (2 * π : ℂ) / (-(I * μ)) ∈ Complex.slitPlane := by
    have e : (2 * π : ℂ) / (-(I * μ)) = ((2 * π / μ : ℝ) : ℂ) * I := by
      rw [div_eq_iff hne]
      push_cast
      rw [show (2 * (π : ℂ) / (μ : ℂ)) * I * -(I * μ) = -((2 * (π : ℂ) / (μ : ℂ)) * (I * I) * μ) by
        ring, Complex.I_mul_I]
      field_simp
    rw [e, Complex.mem_slitPlane_iff]
    right
    rw [Complex.im_ofReal_mul]
    simp [hμ, Real.pi_ne_zero]
  have h1 : Tendsto (fun ε : ℝ => (2 * π : ℂ) / ((ε : ℂ) - I * μ)) (𝓝 0)
      (𝓝 ((2 * π : ℂ) / (-(I * μ)))) := by
    have h2 : Tendsto (fun ε : ℝ => (ε : ℂ) - I * μ) (𝓝 0) (𝓝 (-(I * μ))) := by
      have h3 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 0) (𝓝 0) := by
        have := Complex.continuous_ofReal.tendsto 0
        rwa [Complex.ofReal_zero] at this
      have := h3.sub_const (I * (μ : ℂ))
      rwa [zero_sub] at this
    have hc : ContinuousAt (fun z : ℂ => (2 * π : ℂ) / z) (-(I * μ)) :=
      continuousAt_const.div continuousAt_id hne
    exact hc.tendsto.comp h2
  have h0 : Tendsto (fun ε : ℝ => ((2 * π : ℂ) / ((ε : ℂ) - I * μ)) ^ (1 / 2 : ℂ)) (𝓝 0)
      (𝓝 (((2 * π : ℂ) / (-(I * μ))) ^ (1 / 2 : ℂ))) :=
    (continuousAt_cpow_const hmem).tendsto.comp h1
  rw [fresnel_value hμ] at h0
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fresnel_regularized μ hε).symm

/-- **§2.B, Laplace's method on its exact case.** For the quadratic `S(x) = S₀ + μ (x - x₀)²/2`
with `μ > 0`, `∫ e^{-S/ħ} dx = √(2πħ/μ) e^{-S₀/ħ}`: the formula of the box holds without a
remainder (from Mathlib's `integral_gaussian`). -/
theorem laplace_gaussian {ħ μ : ℝ} (hħ : 0 < ħ) (hμ : 0 < μ) (S₀ x₀ : ℝ) :
    ∫ x : ℝ, Real.exp (-(S₀ + μ * (x - x₀) ^ 2 / 2) / ħ)
      = √(2 * π * ħ / μ) * Real.exp (-S₀ / ħ) := by
  have e : ∀ x : ℝ, Real.exp (-(S₀ + μ * (x - x₀) ^ 2 / 2) / ħ)
      = Real.exp (-S₀ / ħ) * (fun y : ℝ => Real.exp (-(μ / (2 * ħ)) * y ^ 2)) (x - x₀) := by
    intro x
    simp only
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(μ / (2 * ħ)) * y ^ 2)) x₀,
    integral_gaussian, mul_comm]
  congr 2
  field_simp

/-- **§2.B, Stirling by Laplace's method: the phase.** `S(s) = s - ln s` has `S' = 1 - 1/s`,
`S'' = 1/s²`, and `S(s) ≥ 1 = S(1)` for `s > 0`: the minimum is at `s = 1`, where `S'' = 1`. -/
theorem stirling_phase {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => u - Real.log u) (1 - 1 / s) s ∧
      HasDerivAt (fun u : ℝ => 1 - 1 / u) (1 / s ^ 2) s ∧
      1 ≤ s - Real.log s ∧ (1 : ℝ) - Real.log 1 = 1 := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · convert (hasDerivAt_id' s).sub (Real.hasDerivAt_log hs.ne') using 1
    rw [one_div]
  · convert (hasDerivAt_inv hs.ne').const_sub 1 using 1
    · funext u
      rw [one_div]
    · rw [neg_neg, one_div]
  · have := Real.log_le_sub_one_of_pos hs
    linarith

/-- **§2.B, Stirling: the substitution** `x = n s` in the integrand of `n!`:
`(ns)ⁿ e^{-ns} = nⁿ e^{-n(s - ln s)}`. -/
theorem stirling_substitution (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ((n : ℝ) * s) ^ n * Real.exp (-(n * s)) = (n : ℝ) ^ n * Real.exp (-(n * (s - Real.log s))) := by
  rw [mul_pow, show -((n : ℝ) * (s - Real.log s)) = n * Real.log s + -(n * s) by ring,
    Real.exp_add, Real.exp_natCast_mul, Real.exp_log hs]
  ring

/-- **§2.B, Stirling: the two forms of the answer agree.**
`n^{n+1} √(2π/n) e^{-n} = √(2πn) (n/e)ⁿ`. -/
theorem stirling_form (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ^ (n + 1) * √(2 * π / n) * Real.exp (-(n : ℝ))
      = √(2 * π * n) * (n / Real.exp 1) ^ n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : √(2 * π * n) = √(2 * π / n) * n := by
    rw [show 2 * π * (n : ℝ) = 2 * π / n * (n : ℝ) ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
  rw [h1, div_pow, Real.exp_one_pow, Real.exp_neg, pow_succ]
  field_simp

/-- **§2.B, Stirling's formula** itself is Mathlib's `Stirling.factorial_isEquivalent_stirling`
(proved there through Wallis's product, not by Laplace's method). -/
theorem stirling :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (n.factorial : ℝ))
      (fun n : ℕ => √(2 * n * π) * (n / Real.exp 1) ^ n) :=
  Stirling.factorial_isEquivalent_stirling

end StationaryPhase

section Determinants

private theorem hasDerivAt_sin_mul (k s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (k * u)) (k * Real.cos (k * s)) s := by
  convert ((hasDerivAt_id' s).const_mul k).sin using 1
  ring

private theorem hasDerivAt_cos_mul (k s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (k * u)) (-(k * Real.sin (k * s))) s := by
  convert ((hasDerivAt_id' s).const_mul k).cos using 1
  ring

/-- **§2.C–§2.E, the normal modes of the fluctuations around a path of the oscillator.** On
`[0, t]` with zero boundary values, `ξ_j(s) = sin(πjs/t)` is an eigenfunction of the Hessian
`-m ∂ₛ² - mω²` with the eigenvalue `m((πj/t)² - ω²)` (with `ω = 0`: of the free Hessian
`-m ∂ₛ²`). -/
theorem hessian_eigenfunction (m ω : ℝ) {t : ℝ} (ht : t ≠ 0) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (π * j / t * u)) (π * j / t * Real.cos (π * j / t * s)) s ∧
      HasDerivAt (fun u : ℝ => π * j / t * Real.cos (π * j / t * u))
        (-(π * j / t) ^ 2 * Real.sin (π * j / t * s)) s ∧
      -m * (-(π * j / t) ^ 2 * Real.sin (π * j / t * s)) - m * ω ^ 2 * Real.sin (π * j / t * s)
        = m * ((π * j / t) ^ 2 - ω ^ 2) * Real.sin (π * j / t * s) ∧
      Real.sin (π * j / t * 0) = 0 ∧ Real.sin (π * j / t * t) = 0 := by
  refine ⟨hasDerivAt_sin_mul _ _, ?_, by ring, by simp, ?_⟩
  · convert (hasDerivAt_cos_mul (π * j / t) s).const_mul (π * j / t) using 1
    ring
  · rw [div_mul_cancel₀ _ ht, mul_comm]
    exact Real.sin_nat_mul_pi j

/-- **§2.C and §2.E, the ratio of determinants as a convergent product.** The products of the
eigenvalues of `-m ∂ₛ² - mω²` and of `-m ∂ₛ²` both diverge, but the product of their ratios
converges, and to the ratio of Gelfand and Yaglom: `∏_j (1 - (ωt/πj)²) = J(t)/J₀(t)` with
`J(t) = sin(ωt)/ω`, `J₀(t) = t`. This is Euler's product for the sine (Mathlib's
`Real.tendsto_euler_sin_prod`). -/
theorem oscillator_det_ratio {m ω t : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n,
        (m * ((π * (j + 1 : ℕ) / t) ^ 2 - ω ^ 2)) / (m * (π * (j + 1 : ℕ) / t) ^ 2))
      atTop (𝓝 (Real.sin (ω * t) / ω / t)) := by
  have h := (Real.tendsto_euler_sin_prod (ω * t / π)).div_const (ω * t)
  have e1 : π * (ω * t / π) = ω * t := by field_simp
  have e2 : Real.sin (ω * t) / (ω * t) = Real.sin (ω * t) / ω / t := by field_simp
  rw [e1, e2] at h
  refine h.congr fun n => ?_
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hω ht)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **§2.D, zeta regularization gives back the determinant of a positive matrix.** For finitely
many positive eigenvalues, `ζ(s) = Σ λ^{-s}` has `ζ'(0) = -Σ ln λ`, so `e^{-ζ'(0)} = ∏ λ`. -/
theorem zeta_det_finite {ι : Type*} [Fintype ι] (lam : ι → ℝ) (h : ∀ i, 0 < lam i) :
    HasDerivAt (fun s : ℝ => ∑ i, lam i ^ (-s)) (-∑ i, Real.log (lam i)) 0 ∧
      Real.exp (∑ i, Real.log (lam i)) = ∏ i, lam i := by
  constructor
  · have h1 : ∀ i ∈ Finset.univ, HasDerivAt (fun s : ℝ => lam i ^ (-s)) (-Real.log (lam i)) 0 := by
      intro i _
      have := (hasDerivAt_id' (0 : ℝ)).neg.const_rpow (h i)
      simpa using this
    simpa using HasDerivAt.fun_sum h1
  · rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (h i)

/-- **§2.D, the Mellin formula behind the heat-kernel continuation**:
`λ^{-s} = Γ(s)⁻¹ ∫₀^∞ t^{s-1} e^{-tλ} dt` for `λ, s > 0` (Mathlib's
`Real.integral_rpow_mul_exp_neg_mul_Ioi`). -/
theorem mellin_power {lam s : ℝ} (hl : 0 < lam) (hs : 0 < s) :
    lam ^ (-s)
      = 1 / Real.Gamma s * ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(lam * t)) := by
  have hG := (Real.Gamma_pos_of_pos hs).ne'
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hl, Real.rpow_neg hl.le, one_div, one_div,
    Real.inv_rpow hl.le]
  field_simp

/-- **§2.E, the Jacobi equation of the oscillator.** `J(s) = sin(ωs)/ω` solves
`-m J'' - mω² J = 0` with `J(0) = 0`, `J'(0) = 1`; the free `J₀(s) = s` is
`Comparison.jacobi_plane`. -/
theorem jacobi_oscillator {ω : ℝ} (hω : ω ≠ 0) (m s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (ω * u) / ω) (Real.cos (ω * s)) s ∧
      HasDerivAt (fun u : ℝ => Real.cos (ω * u)) (-(ω * Real.sin (ω * s))) s ∧
      -m * (-(ω * Real.sin (ω * s))) - m * ω ^ 2 * (Real.sin (ω * s) / ω) = 0 ∧
      Real.sin (ω * 0) / ω = 0 ∧ Real.cos (ω * 0) = 1 := by
  refine ⟨?_, hasDerivAt_cos_mul _ _, by field_simp; ring, by simp, by simp⟩
  convert (hasDerivAt_sin_mul ω s).div_const ω using 1
  field_simp

/-- **§2.D, a zero eigenvalue exactly when `J(T) = 0`** (Problem 25.74 on the oscillator): for
`ω, t > 0` some Dirichlet eigenvalue `m((πj/t)² - ω²)`, `j ≥ 1`, vanishes if and only if
`J(t) = sin(ωt)/ω = 0`. -/
theorem zero_mode_iff_jacobi {m ω t : ℝ} (hm : m ≠ 0) (hω : 0 < ω) (ht : 0 < t) :
    (∃ j : ℕ, j ≠ 0 ∧ m * ((π * j / t) ^ 2 - ω ^ 2) = 0) ↔ Real.sin (ω * t) / ω = 0 := by
  rw [div_eq_zero_iff, or_iff_left hω.ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨j, -, hj⟩
    refine ⟨j, ?_⟩
    have h1 : (π * j / t) ^ 2 - ω ^ 2 = 0 := by simpa [hm] using hj
    have h2 : (π * j / t - ω) * (π * j / t + ω) = 0 := by linear_combination h1
    have h3 : π * j / t + ω ≠ 0 := by positivity
    have h4 : π * j / t = ω := by
      have := (mul_eq_zero.1 h2).resolve_right h3
      linarith
    rw [← h4]
    push_cast
    field_simp
  · rintro ⟨k, hk⟩
    have hpos : 0 < (k : ℝ) := by
      rcases le_or_gt (k : ℝ) 0 with hneg | hpos
      · have h1 : (k : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg Real.pi_pos.le
        have h2 : 0 < ω * t := by positivity
        linarith
      · exact hpos
    have hk0 : 0 < k := by exact_mod_cast hpos
    refine ⟨k.toNat, by omega, ?_⟩
    have e : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have := Int.toNat_of_nonneg hk0.le
      exact_mod_cast this
    rw [e]
    have h5 : π * k / t = ω := by
      field_simp
      linarith
    rw [h5]
    ring

end Determinants

/-! ## §2.E and §3.C. The classical action of the oscillator and the Mehler kernel -/

section Oscillator

/-- The action of the classical path of the oscillator from `x` to `y` in time `t` (§2.E):
`S₀ = mω/(2 sin ωt) ((x² + y²) cos ωt - 2xy)`. -/
noncomputable def oscAction (m ω x y t : ℝ) : ℝ :=
  m * ω / (2 * Real.sin (ω * t)) * ((x ^ 2 + y ^ 2) * Real.cos (ω * t) - 2 * x * y)

/-- The classical path of the oscillator from `x` at `s = 0` to `y` at `s = t`. -/
noncomputable def oscPath (ω x y t s : ℝ) : ℝ :=
  (x * Real.sin (ω * (t - s)) + y * Real.sin (ω * s)) / Real.sin (ω * t)

/-- The velocity of that path. -/
noncomputable def oscVel (ω x y t s : ℝ) : ℝ :=
  ω * (y * Real.cos (ω * s) - x * Real.cos (ω * (t - s))) / Real.sin (ω * t)

/-- **§2.E, the classical path of the oscillator**: it has the velocity `oscVel`, it solves
Newton's equation `φ'' = -ω² φ`, and for `sin ωt ≠ 0` it joins `x` to `y`. -/
theorem oscPath_solves (ω x y t s : ℝ) :
    HasDerivAt (oscPath ω x y t) (oscVel ω x y t s) s ∧
      HasDerivAt (oscVel ω x y t) (-ω ^ 2 * oscPath ω x y t s) s ∧
      (Real.sin (ω * t) ≠ 0 → oscPath ω x y t 0 = x ∧ oscPath ω x y t t = y) := by
  have h1 : HasDerivAt (fun u : ℝ => Real.sin (ω * (t - u))) (-(ω * Real.cos (ω * (t - s)))) s := by
    convert (((hasDerivAt_id' s).const_sub t).const_mul ω).sin using 1
    ring
  have h2 : HasDerivAt (fun u : ℝ => Real.cos (ω * (t - u))) (ω * Real.sin (ω * (t - s))) s := by
    convert (((hasDerivAt_id' s).const_sub t).const_mul ω).cos using 1
    ring
  refine ⟨?_, ?_, fun h => ⟨?_, ?_⟩⟩
  · show HasDerivAt (fun u : ℝ => (x * Real.sin (ω * (t - u)) + y * Real.sin (ω * u))
      / Real.sin (ω * t)) _ s
    convert ((h1.const_mul x).add ((hasDerivAt_sin_mul ω s).const_mul y)).div_const _ using 1
    unfold oscVel
    ring
  · show HasDerivAt (fun u : ℝ => ω * (y * Real.cos (ω * u) - x * Real.cos (ω * (t - u)))
      / Real.sin (ω * t)) _ s
    convert ((((hasDerivAt_cos_mul ω s).const_mul y).sub (h2.const_mul x)).const_mul ω).div_const _
      using 1
    unfold oscPath
    ring
  · unfold oscPath
    simp
    field_simp
  · unfold oscPath
    simp
    field_simp

/-- **§3.C, Lemma 16.9 on the oscillator**: `∂S₀/∂x = -k(0)` and `∂S₀/∂y = k(t)` with the momentum
`k = m φ'` of the classical path. -/
theorem oscAction_endpoints (m ω x y t : ℝ) :
    HasDerivAt (fun x : ℝ => oscAction m ω x y t) (-(m * oscVel ω x y t 0)) x ∧
      HasDerivAt (fun y : ℝ => oscAction m ω x y t) (m * oscVel ω x y t t) y := by
  constructor
  · unfold oscAction oscVel
    convert ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).mul_const (Real.cos (ω * t))).sub
      (((hasDerivAt_id' x).const_mul 2).mul_const y)).const_mul
      (m * ω / (2 * Real.sin (ω * t))) using 1
    simp
    ring
  · unfold oscAction oscVel
    convert ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).mul_const (Real.cos (ω * t))).sub
      ((hasDerivAt_id' y).const_mul (2 * x))).const_mul
      (m * ω / (2 * Real.sin (ω * t))) using 1
    simp
    ring

/-- **§3.C, formula (16.13) and the Van Vleck factor on the oscillator**:
`∂²S₀/∂x∂y = -mω/sin ωt = -m/J(t)` with `J(t) = sin(ωt)/ω`, and `∂²S₀/∂y² = mω cos ωt/sin ωt`.
At a conjugate time, `sin ωt = 0`, the mixed derivative is infinite (Prop 16.10). -/
theorem oscAction_second {ω : ℝ} (hω : ω ≠ 0) (m x y t : ℝ) :
    HasDerivAt (fun y : ℝ => -(m * oscVel ω x y t 0)) (-(m / (Real.sin (ω * t) / ω))) y ∧
      HasDerivAt (fun y : ℝ => m * oscVel ω x y t t)
        (m * ω * Real.cos (ω * t) / Real.sin (ω * t)) y := by
  constructor
  · unfold oscVel
    convert (((((hasDerivAt_id' y).mul_const (Real.cos (ω * 0))).sub_const
      (x * Real.cos (ω * (t - 0)))).const_mul ω).div_const (Real.sin (ω * t))).const_mul m |>.neg
      using 1
    simp
    field_simp
  · unfold oscVel
    convert (((((hasDerivAt_id' y).mul_const (Real.cos (ω * t))).sub_const
      (x * Real.cos (ω * (t - t)))).const_mul ω).div_const (Real.sin (ω * t))).const_mul m using 1
    ring

/-- **§3.C, Lemma 16.12 on the oscillator: the Hamilton–Jacobi equation.** For `sin ωt ≠ 0`,
`∂S₀/∂t = -h(y, ∂S₀/∂y)` with `h(y, k) = k²/(2m) + mω²y²/2`. -/
theorem oscAction_hamilton_jacobi {m ω t : ℝ} (hm : m ≠ 0) (hs : Real.sin (ω * t) ≠ 0)
    (x y : ℝ) :
    HasDerivAt (fun t : ℝ => oscAction m ω x y t)
      (-((m * oscVel ω x y t t) ^ 2 / (2 * m) + m * ω ^ 2 * y ^ 2 / 2)) t := by
  have hD : HasDerivAt (fun u : ℝ => 2 * Real.sin (ω * u)) (2 * (ω * Real.cos (ω * t))) t :=
    (hasDerivAt_sin_mul ω t).const_mul 2
  have hq := (hasDerivAt_const t (m * ω)).div hD (mul_ne_zero two_ne_zero hs)
  have hN : HasDerivAt (fun u : ℝ => (x ^ 2 + y ^ 2) * Real.cos (ω * u) - 2 * x * y)
      ((x ^ 2 + y ^ 2) * -(ω * Real.sin (ω * t))) t :=
    ((hasDerivAt_cos_mul ω t).const_mul (x ^ 2 + y ^ 2)).sub_const _
  unfold oscAction oscVel
  convert hq.mul hN using 1
  rw [sub_self, mul_zero]
  have hsc := Real.sin_sq_add_cos_sq (ω * t)
  have key : -((m * (ω * (y * Real.cos (ω * t) - x * 1) / Real.sin (ω * t))) ^ 2 / (2 * m)
        + m * ω ^ 2 * y ^ 2 / 2)
      - ((0 * (2 * Real.sin (ω * t)) - m * ω * (2 * (ω * Real.cos (ω * t))))
            / (2 * Real.sin (ω * t)) ^ 2 * ((x ^ 2 + y ^ 2) * Real.cos (ω * t) - 2 * x * y)
          + m * ω / (2 * Real.sin (ω * t)) * ((x ^ 2 + y ^ 2) * -(ω * Real.sin (ω * t))))
      = m * ω ^ 2 * x ^ 2 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 - 1)
          / (2 * Real.sin (ω * t) ^ 2) := by
    have h2m : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
    field_simp
    ring
  rw [hsc, sub_self, mul_zero, zero_div, sub_eq_zero] at key
  rw [Real.cos_zero]
  exact key

/-- **§2.E, the action is the integral of the Lagrangian along the classical path**: for
`sin ωt ≠ 0`, `∫₀ᵗ (m φ'²/2 - mω² φ²/2) ds = mω/(2 sin ωt) ((x² + y²) cos ωt - 2xy)`. -/
theorem oscAction_integral {ω t : ℝ} (hs : Real.sin (ω * t) ≠ 0) (m x y : ℝ) :
    ∫ s in (0 : ℝ)..t, (m / 2 * oscVel ω x y t s ^ 2 - m * ω ^ 2 / 2 * oscPath ω x y t s ^ 2)
      = oscAction m ω x y t := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => m / 2 * (oscPath ω x y t u * oscVel ω x y t u))
        (m / 2 * oscVel ω x y t s ^ 2 - m * ω ^ 2 / 2 * oscPath ω x y t s ^ 2) s := by
    intro s _
    obtain ⟨h1, h2, -⟩ := oscPath_solves ω x y t s
    convert (h1.mul h2).const_mul (m / 2) using 1
    ring
  have hc : Continuous fun s : ℝ =>
      m / 2 * oscVel ω x y t s ^ 2 - m * ω ^ 2 / 2 * oscPath ω x y t s ^ 2 := by
    unfold oscVel oscPath
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  unfold oscPath oscVel oscAction
  simp
  field_simp
  ring

/-- **§2.E, the conjugate point.** Every path of the oscillator leaving `x`, whatever its initial
velocity `v`, is at `-x` at the time `π/ω`, and there `J(π/ω) = sin(π)/ω = 0`. -/
theorem conjugate_point {ω : ℝ} (hω : ω ≠ 0) (x v : ℝ) :
    x * Real.cos (ω * (π / ω)) + v / ω * Real.sin (ω * (π / ω)) = -x ∧
      Real.sin (ω * (π / ω)) / ω = 0 := by
  rw [mul_div_cancel₀ _ hω]
  simp

/-- **§2.E, the sanity check `ω → 0`.** The Jacobi field `sin(ωt)/ω` tends to the free `J₀ = t`
and the action of the oscillator to the free action `m (x - y)²/(2t)` (for `t ≠ 0`). -/
theorem oscillator_free_limit {t : ℝ} (ht : t ≠ 0) (m x y : ℝ) :
    Tendsto (fun ω : ℝ => Real.sin (ω * t) / ω) (𝓝[≠] 0) (𝓝 t) ∧
      Tendsto (fun ω : ℝ => oscAction m ω x y t) (𝓝[≠] 0) (𝓝 (m * (x - y) ^ 2 / (2 * t))) := by
  have h1 : Tendsto (fun ω : ℝ => Real.sin (ω * t) / ω) (𝓝[≠] 0) (𝓝 t) := by
    have hd : HasDerivAt (fun ω : ℝ => Real.sin (ω * t)) t 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).mul_const t).sin using 1
      simp
    have := hasDerivAt_iff_tendsto_slope_zero.1 hd
    refine this.congr fun ω => ?_
    simp [div_eq_inv_mul]
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun ω : ℝ => (Real.sin (ω * t) / ω)⁻¹) (𝓝[≠] 0) (𝓝 t⁻¹) := h1.inv₀ ht
  have h3 : Tendsto (fun ω : ℝ => (x ^ 2 + y ^ 2) * Real.cos (ω * t) - 2 * x * y) (𝓝[≠] 0)
      (𝓝 ((x ^ 2 + y ^ 2) * Real.cos (0 * t) - 2 * x * y)) := by
    have hc : Continuous fun ω : ℝ => (x ^ 2 + y ^ 2) * Real.cos (ω * t) - 2 * x * y := by
      fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := ((h2.mul h3).const_mul (m / 2))
  have e : m / 2 * (t⁻¹ * ((x ^ 2 + y ^ 2) * Real.cos (0 * t) - 2 * x * y))
      = m * (x - y) ^ 2 / (2 * t) := by
    simp
    field_simp
    ring
  rw [e] at h4
  refine h4.congr fun ω => ?_
  unfold oscAction
  rw [inv_div]
  ring

/-- The amplitude of the Mehler kernel without its constant: `(sin ωt)^{-1/2}`. -/
noncomputable def mehlerAmp (ω t : ℝ) : ℝ := (√(Real.sin (ω * t)))⁻¹

/-- The Mehler kernel without its constant factor: `(sin ωt)^{-1/2} e^{iS₀/ħ}` (§2.E). -/
noncomputable def mehlerKernel (m ω ħ x y t : ℝ) : ℂ :=
  (mehlerAmp ω t : ℂ) * cexp (I * oscAction m ω x y t / ħ)

/-- The amplitude of the Mehler kernel solves the transport equation: for `sin ωt > 0`,
`a' = -(ω cos ωt / (2 sin ωt)) a`. -/
theorem mehlerAmp_dt {ω t : ℝ} (hs : 0 < Real.sin (ω * t)) :
    HasDerivAt (fun u : ℝ => mehlerAmp ω u)
      (-(ω * Real.cos (ω * t) / (2 * Real.sin (ω * t))) * mehlerAmp ω t) t := by
  have hr : √(Real.sin (ω * t)) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h := ((hasDerivAt_sin_mul ω t).sqrt hs.ne').inv hr
  unfold mehlerAmp
  convert h using 1
  have h2 : Real.sin (ω * t) = √(Real.sin (ω * t)) ^ 2 := (Real.sq_sqrt hs.le).symm
  generalize √(Real.sin (ω * t)) = r at hr h2 ⊢
  rw [h2]
  field_simp

/-- **§2.E, the Mehler kernel solves the Schrödinger equation of the oscillator** (on the line,
for `0 < sin ωt`, without the constant factor):
`iħ ∂ₜK = -(ħ²/2m) ∂_y²K + (mω²y²/2) K`. The proof joins the Hamilton–Jacobi equation of the
action, the transport equation of the amplitude and `QMFoundations.wkb_residual`. -/
theorem mehler_solves {m ω ħ t : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (hs : 0 < Real.sin (ω * t))
    (x y : ℝ) :
    I * ħ * deriv (fun t : ℝ => mehlerKernel m ω ħ x y t) t =
      -((ħ : ℂ) ^ 2 / (2 * m)) *
          deriv (fun y : ℝ => deriv (fun y : ℝ => mehlerKernel m ω ħ x y t) y) y
        + ((m * ω ^ 2 * y ^ 2 / 2 : ℝ) : ℂ) * mehlerKernel m ω ħ x y t := by
  have hω : ω ≠ 0 := by
    rintro rfl
    simp at hs
  have ht := QMFoundations.polar_deriv ħ (mehlerAmp_dt hs)
    (oscAction_hamilton_jacobi hm hs.ne' x y)
  have hy1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => mehlerKernel m ω ħ x y t)
      ((((0 : ℝ) : ℂ) + I * (mehlerAmp ω t : ℂ) * ((m * oscVel ω x y t t : ℝ) : ℂ) / ħ)
        * cexp (I * oscAction m ω x y t / ħ)) y := fun y =>
    QMFoundations.polar_deriv (a := fun _ => mehlerAmp ω t) ħ (hasDerivAt_const y _)
      (oscAction_endpoints m ω x y t).2
  have hy2 := QMFoundations.polar_deriv2 (a := fun _ => mehlerAmp ω t) (a' := fun _ => 0)
    (S := fun y => oscAction m ω x y t) (S' := fun y => m * oscVel ω x y t t) ħ
    (hasDerivAt_const y _) (oscAction_endpoints m ω x y t).2 (hasDerivAt_const y _)
    (oscAction_second hω m x y t).2
  have e1 : deriv (fun y : ℝ => mehlerKernel m ω ħ x y t) = fun y : ℝ =>
      (((0 : ℝ) : ℂ) + I * (mehlerAmp ω t : ℂ) * ((m * oscVel ω x y t t : ℝ) : ℂ) / ħ)
        * cexp (I * oscAction m ω x y t / ħ) := funext fun y => (hy1 y).deriv
  have e2 : deriv (fun t : ℝ => mehlerKernel m ω ħ x y t) t = _ := ht.deriv
  rw [e1, e2, hy2.deriv]
  have hres := QMFoundations.wkb_residual hħ m (m * ω ^ 2 * y ^ 2 / 2) (mehlerAmp ω t)
    (-(ω * Real.cos (ω * t) / (2 * Real.sin (ω * t))) * mehlerAmp ω t) 0 0
    (-((m * oscVel ω x y t t) ^ 2 / (2 * m) + m * ω ^ 2 * y ^ 2 / 2)) (m * oscVel ω x y t t)
    (m * ω * Real.cos (ω * t) / Real.sin (ω * t)) (cexp (I * oscAction m ω x y t / ħ))
    (by ring) (by field_simp; ring)
  unfold mehlerKernel
  push_cast at hres ⊢
  linear_combination hres

end Oscillator

section GreenLegendre

/-- **§2.F, the resolvent as the Laplace transform of the propagator, on one eigenvalue.** For a
real number `a`, `ħ > 0` and `Im z > 0`: `(i/ħ) ∫₀^∞ e^{-i(a - z)t/ħ} dt = 1/(a - z)`. -/
theorem resolvent_laplace_scalar {ħ : ℝ} (hħ : 0 < ħ) (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    I / ħ * ∫ t in Set.Ioi (0 : ℝ), cexp (-(I * (a - z) / ħ) * t) = 1 / (a - z) := by
  have hne : (a : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hz.ne' this
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have e : -(I * ((a : ℂ) - z) / ħ) = ((1 / ħ : ℝ) : ℂ) * (-(I * ((a : ℂ) - z))) := by
    push_cast
    ring
  have hre : (-(I * ((a : ℂ) - z) / ħ)).re < 0 := by
    rw [e, Complex.re_ofReal_mul]
    have : (-(I * ((a : ℂ) - z))).re = -z.im := by simp
    rw [this]
    have : 0 < 1 / ħ := by positivity
    nlinarith
  rw [integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

/-- **§2.F, Prop 16.4: the derivative of a Legendre transform.** If `∂ₜS₀ = -E` at `t = τ(E)`,
then `W(E) = S₀(τ(E)) + E τ(E)` has `∂W/∂E = τ(E)`: the derivative of the reduced action in the
energy is the time. -/
theorem legendre_deriv {S τ : ℝ → ℝ} {S' τ' E : ℝ} (hS : HasDerivAt S S' (τ E))
    (hτ : HasDerivAt τ τ' E) (hst : S' = -E) :
    HasDerivAt (fun e : ℝ => S (τ e) + e * τ e) (τ E) E := by
  have h := (hS.comp E hτ).add ((hasDerivAt_id' E).mul hτ)
  have e : S' * τ' + (1 * τ E + E * τ') = τ E := by
    rw [hst]
    ring
  rw [e] at h
  exact h

/-- **§2.F, Legendre duality inverts second derivatives.** If `∂ₜS₀(τ(e)) = -e` for all `e`, then
`∂ₜ²S₀ · τ'(E) = -1`, that is `∂²W/∂E² = τ' = -(∂ₜ²S₀)⁻¹`. -/
theorem legendre_second {S' τ : ℝ → ℝ} {S'' τ' E : ℝ} (hS' : HasDerivAt S' S'' (τ E))
    (hτ : HasDerivAt τ τ' E) (hst : ∀ e, S' (τ e) = -e) : S'' * τ' = -1 := by
  have h1 : HasDerivAt (fun e : ℝ => S' (τ e)) (S'' * τ') E := hS'.comp E hτ
  have h2 : HasDerivAt (fun e : ℝ => S' (τ e)) (-1) E := by
    rw [funext hst]
    exact (hasDerivAt_id' E).neg
  exact h1.unique h2

/-- **§2.F and §3.C, the reduced action of the free particle.** For `S₀ = m d²/(2t)` with the
distance `d > 0`, the time `τ = d √(m/(2E))` solves `∂ₜS₀ = -E`, and
`W = S₀ + Eτ = √(2mE) d = k d`: the momentum times the distance. -/
theorem free_reduced_action {m E d : ℝ} (hm : 0 < m) (hE : 0 < E) (hd : 0 < d) :
    -(m * d ^ 2 / (2 * (d * √(m / (2 * E))) ^ 2)) = -E ∧
      m * d ^ 2 / (2 * (d * √(m / (2 * E)))) + E * (d * √(m / (2 * E))) = √(2 * m * E) * d := by
  have hr2 : √(m / (2 * E)) ^ 2 = m / (2 * E) := Real.sq_sqrt (by positivity)
  have hr : 0 < √(m / (2 * E)) := Real.sqrt_pos.2 (by positivity)
  have hk : √(2 * m * E) = 2 * E * √(m / (2 * E)) := by
    rw [show 2 * m * E = (2 * E * √(m / (2 * E))) ^ 2 by rw [mul_pow, hr2]; field_simp,
      Real.sqrt_sq (by positivity)]
  rw [hk]
  generalize √(m / (2 * E)) = r at hr2 hr
  have hm' : m = 2 * E * r ^ 2 := by rw [hr2]; field_simp
  constructor
  · rw [mul_pow, hr2]
    field_simp
  · rw [hm']
    field_simp
    ring

/-- **§2.F and §3.A, the local momentum and the amplitude in one dimension.** For `V < E` the
momentum `k = √(2m(E - V))` has `∂k/∂E = m/k`, so with `∂ₓ∂_E W = -m/k(x)` and
`∂_y∂_E W = m/k(y)` the amplitude is `D = m²/(k(x) k(y))`. -/
theorem momentum_dE {m E V : ℝ} (hm : 0 < m) (hV : V < E) :
    HasDerivAt (fun e : ℝ => √(2 * m * (e - V))) (m / √(2 * m * (E - V))) E := by
  have hpos : 0 < 2 * m * (E - V) := by nlinarith
  have hr : √(2 * m * (E - V)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  convert (((hasDerivAt_id' E).sub_const V).const_mul (2 * m)).sqrt hpos.ne' using 1
  field_simp

end GreenLegendre

/-! ## §3. Quantization, the ground state and the geometry of the action -/

section Quantization

/-- **§3.A, the reduced action of a lap.** On a path of energy `E`, `m v²/2 + V = E`, the
integrand `L + E` is `m v² = k v` with `k = m v`. -/
theorem lagrangian_plus_energy {m v V E : ℝ} (h : m / 2 * v ^ 2 + V = E) :
    (m / 2 * v ^ 2 - V) + E = (m * v) * v := by
  linear_combination -h

/-- **§3.A, the phase of the two turning points**: `e^{i(θ - π)} = -e^{iθ}`. -/
theorem turning_phase (θ : ℝ) : cexp (I * ((θ - π : ℝ) : ℂ)) = -cexp (I * (θ : ℂ)) := by
  have e : I * ((θ - π : ℝ) : ℂ) = I * (θ : ℂ) - π * I := by
    push_cast
    ring
  rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- **§3.A, the sum over laps** as a geometric series: for `‖r‖ < 1`,
`Σ_n N rⁿ = N/(1 - r)`. (For the lesson's `r` of modulus one the series is formal; the pole of
the right side is what is used.) -/
theorem lap_series {r : ℂ} (hr : ‖r‖ < 1) (N : ℂ) :
    HasSum (fun n : ℕ => N * r ^ n) (N / (1 - r)) := by
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hr).mul_left N

/-- **§3.A, the Bohr–Sommerfeld condition is the pole of the summed series.** The denominator
`1 - e^{i(W/ħ - π)}` vanishes exactly when `W = 2πħ (j + 1/2)` for an integer `j`. -/
theorem bohr_sommerfeld_pole {ħ : ℝ} (hħ : ħ ≠ 0) (W : ℝ) :
    1 - cexp (I * ((W / ħ - π : ℝ) : ℂ)) = 0 ↔ ∃ j : ℤ, W = 2 * π * ħ * (j + 1 / 2) := by
  rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    have h2 : W / ħ = n * (2 * π) + π := by linarith
    rw [div_eq_iff hħ] at h2
    rw [h2]
    ring
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h : W / ħ - π = j * (2 * π) := by
      rw [hj]
      field_simp
      ring
    rw [h]
    push_cast
    ring

/-- **§3.A, the area of the oscillator's ellipse.** The semi-axes `√(2mE)` and `√(2E/(mω²))`
give the area `π a b = 2πE/ω`. -/
theorem ellipse_area {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    π * √(2 * m * E) * √(2 * E / (m * ω ^ 2)) = 2 * π * E / ω := by
  rw [mul_assoc, ← Real.sqrt_mul (by positivity),
    show 2 * m * E * (2 * E / (m * ω ^ 2)) = (2 * E / ω) ^ 2 by field_simp,
    Real.sqrt_sq (by positivity)]
  ring

/-- **§3.A, Problem 16.5: the lap integral of the oscillator, as an integral.** With the turning
points `±A`, `A = √(2E/(mω²))`, and `k(x) = √(2m(E - mω²x²/2))`:
`∮ k dx = 2 ∫_{-A}^{A} k(x) dx = 2πE/ω` (from Mathlib's `integral_sqrt_one_sub_sq`). -/
theorem oscillator_lap_integral {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    2 * ∫ x in (-√(2 * E / (m * ω ^ 2)))..√(2 * E / (m * ω ^ 2)),
        √(2 * m * (E - m * ω ^ 2 * x ^ 2 / 2)) = 2 * π * E / ω := by
  have hA : 0 < √(2 * E / (m * ω ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hA2 : √(2 * E / (m * ω ^ 2)) ^ 2 = 2 * E / (m * ω ^ 2) := Real.sq_sqrt (by positivity)
  have harea := ellipse_area hm hω hE
  generalize √(2 * E / (m * ω ^ 2)) = A at hA hA2 harea
  have e : ∀ x : ℝ, √(2 * m * (E - m * ω ^ 2 * x ^ 2 / 2))
      = √(2 * m * E) * (fun u : ℝ => √(1 - u ^ 2)) (x / A) := by
    intro x
    simp only
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [div_pow, hA2]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u : ℝ => √(1 - u ^ 2)) hA.ne', neg_div,
    div_self hA.ne', integral_sqrt_one_sub_sq, smul_eq_mul, ← harea]
  ring

/-- **§3.A, the levels of the oscillator from Bohr and Sommerfeld are the exact ones**: the
condition `∮ k dx = 2πħ (j + 1/2)` with `∮ k dx = 2πE/ω` holds if and only if
`E = ħω (j + 1/2)`. -/
theorem bohr_sommerfeld_oscillator {m ω E ħ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) (j : ℕ) :
    (2 * ∫ x in (-√(2 * E / (m * ω ^ 2)))..√(2 * E / (m * ω ^ 2)),
        √(2 * m * (E - m * ω ^ 2 * x ^ 2 / 2))) = 2 * π * ħ * (j + 1 / 2)
      ↔ E = ħ * ω * (j + 1 / 2) := by
  rw [oscillator_lap_integral hm hω hE]
  have hπ := Real.pi_pos
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp

end Quantization

section GroundState

/-- **§3.B, the free energy tends to the ground-state energy**, for finitely many levels: if
`E₀` is the least of the numbers `E i`, then `-(1/β) ln Σ_i e^{-βE_i} → E₀` as `β → ∞`. -/
theorem free_energy_limit {ι : Type*} [Fintype ι] (E : ι → ℝ) (i₀ : ι)
    (hmin : ∀ i, E i₀ ≤ E i) :
    Tendsto (fun β : ℝ => -(1 / β) * Real.log (∑ i, Real.exp (-β * E i))) atTop (𝓝 (E i₀)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  have hlow : Tendsto (fun β : ℝ => E i₀ - Real.log (Fintype.card ι) / β) atTop (𝓝 (E i₀)) := by
    have := (tendsto_const_nhds (x := E i₀)).sub
      ((tendsto_const_nhds (x := Real.log (Fintype.card ι))).div_atTop tendsto_id)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    have hb : 0 < 1 / β := by positivity
    have hle : ∑ i, Real.exp (-β * E i) ≤ Fintype.card ι * Real.exp (-β * E i₀) := by
      calc ∑ i, Real.exp (-β * E i) ≤ ∑ _i : ι, Real.exp (-β * E i₀) :=
            Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 (by nlinarith [hmin i])
        _ = Fintype.card ι * Real.exp (-β * E i₀) := by simp
    have hpos : 0 < ∑ i, Real.exp (-β * E i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, Finset.mem_univ _⟩
    have hL := Real.log_le_log hpos hle
    rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at hL
    have e1 : E i₀ - Real.log (Fintype.card ι) / β
        = 1 / β * (β * E i₀ - Real.log (Fintype.card ι)) := by field_simp
    have e2 : -(1 / β) * Real.log (∑ i, Real.exp (-β * E i))
        = 1 / β * (-Real.log (∑ i, Real.exp (-β * E i))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    have hb : 0 < 1 / β := by positivity
    have hge : Real.exp (-β * E i₀) ≤ ∑ i, Real.exp (-β * E i) :=
      Finset.single_le_sum (f := fun i => Real.exp (-β * E i)) (fun i _ => (Real.exp_pos _).le)
        (Finset.mem_univ i₀)
    have hL := Real.log_le_log (Real.exp_pos _) hge
    rw [Real.log_exp] at hL
    have e1 : E i₀ = 1 / β * (β * E i₀) := by field_simp
    have e2 : -(1 / β) * Real.log (∑ i, Real.exp (-β * E i))
        = 1 / β * (-Real.log (∑ i, Real.exp (-β * E i))) := by ring
    rw [e2]
    calc 1 / β * -Real.log (∑ i, Real.exp (-β * E i)) ≤ 1 / β * (β * E i₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hb.le
      _ = E i₀ := e1.symm

private theorem hasDerivAt_sinh_mul (k s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sinh (k * u)) (k * Real.cosh (k * s)) s := by
  convert ((hasDerivAt_id' s).const_mul k).sinh using 1
  ring

private theorem hasDerivAt_cosh_mul (k s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cosh (k * u)) (k * Real.sinh (k * s)) s := by
  convert ((hasDerivAt_id' s).const_mul k).cosh using 1
  ring

/-- **§3.B and §5.A, the Jacobi field of the static path.** `J(s) = sinh(Ωs)/Ω` solves
`-J'' + Ω² J = 0` with `J(0) = 0`, `J'(0) = 1` (for `Ω = 1` this is
`jacobi_hyperbolic` of `Comparison.lean`). -/
theorem jacobi_static {Ω : ℝ} (hΩ : Ω ≠ 0) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sinh (Ω * u) / Ω) (Real.cosh (Ω * s)) s ∧
      HasDerivAt (fun u : ℝ => Real.cosh (Ω * u)) (Ω ^ 2 * (Real.sinh (Ω * s) / Ω)) s ∧
      Real.sinh (Ω * 0) / Ω = 0 ∧ Real.cosh (Ω * 0) = 1 := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · convert (hasDerivAt_sinh_mul Ω s).div_const Ω using 1
    field_simp
  · convert hasDerivAt_cosh_mul Ω s using 1
    field_simp

/-- **§3.B and §5.A, the prefactor of the static path.** For `x = Ωτ > 0`:
`x/sinh x = 2x/(eˣ - e⁻ˣ) = 2x e⁻ˣ/(1 - e^{-2x})`, so `B ≈ 2Ωτ e^{-Ωτ}` up to the factor
`1/(1 - e^{-2Ωτ})`, and `sinh x = eˣ/2 - e⁻ˣ/2` (the lesson's `det S_e'' ≈ e^{Ωτ}/(2Ω)`). -/
theorem static_prefactor {x : ℝ} (hx : 0 < x) :
    x / Real.sinh x = 2 * x / (Real.exp x - Real.exp (-x)) ∧
      x / Real.sinh x = 2 * x * Real.exp (-x) / (1 - Real.exp (-(2 * x))) := by
  have h1 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h3 : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  rw [Real.sinh_eq, h1, h2]
  generalize Real.exp (-x) = a at h3 h4
  have h5 : 1 - a ^ 2 ≠ 0 := by nlinarith
  have h6 : a⁻¹ - a ≠ 0 := by
    have : a⁻¹ - a = (1 - a ^ 2) / a := by field_simp
    rw [this]
    exact div_ne_zero h5 h4.ne'
  constructor
  · field_simp
  · field_simp

/-- **§3.B, where the zero-point energy comes from.** With `B = ωτ/sinh ωτ` the contribution
`-(1/τ) ln B^{1/2}` to the free energy tends to `ω/2` as `τ → ∞` (times `ħ`: the zero-point energy
`ħω/2`). -/
theorem zero_point_limit {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun τ : ℝ => -(1 / τ) * Real.log (√(ω * τ / Real.sinh (ω * τ)))) atTop
      (𝓝 (ω / 2)) := by
  have ha : Tendsto (fun τ : ℝ => Real.log τ / τ) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hb : Tendsto (fun τ : ℝ => Real.log (2 * ω) / τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto (fun τ : ℝ => Real.exp (-(2 * (ω * τ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => -(2 * ω) * τ) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    refine (Real.tendsto_exp_atBot.comp h1).congr fun τ => ?_
    simp only [Function.comp]
    congr 1
    ring
  have hc : Tendsto (fun τ : ℝ => Real.log (1 - Real.exp (-(2 * (ω * τ))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => 1 - Real.exp (-(2 * (ω * τ)))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def] using this
  have hd : Tendsto (fun τ : ℝ => Real.log (1 - Real.exp (-(2 * (ω * τ)))) / τ) atTop (𝓝 0) :=
    hc.div_atTop tendsto_id
  have hG : Tendsto (fun τ : ℝ => ω / 2 - 1 / 2 * (Real.log (2 * ω) / τ + Real.log τ / τ
      - Real.log (1 - Real.exp (-(2 * (ω * τ)))) / τ)) atTop (𝓝 (ω / 2)) := by
    have := (tendsto_const_nhds (x := ω / 2)).sub (((hb.add ha).sub hd).const_mul (1 / 2))
    simpa using this
  refine hG.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  have hx : 0 < ω * τ := by positivity
  have hsp := (static_prefactor hx).2
  have h3 : Real.exp (-(2 * (ω * τ))) < 1 := by
    have := Real.exp_lt_exp.2 (show -(2 * (ω * τ)) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h4 : 0 < 1 - Real.exp (-(2 * (ω * τ))) := by linarith
  rw [hsp, Real.log_sqrt (by positivity), Real.log_div (by positivity) h4.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    show 2 * (ω * τ) = 2 * ω * τ by ring, Real.log_mul (by positivity) hτ.ne']
  field_simp
  ring

end GroundState

section Geometry

/-- **§3.C, the eikonal equation on the line.** For a continuous potential, the reduced action
`W(x) = ∫ₐˣ √(2m(E - V)) du` has `W' = √(2m(E - V(x)))`, and in the allowed region
`W'² = 2m(E - V)`. -/
theorem eikonal_one_dim {V : ℝ → ℝ} (hV : Continuous V) {m E : ℝ} (hm : 0 ≤ m) (a x : ℝ)
    (hx : V x ≤ E) :
    HasDerivAt (fun y : ℝ => ∫ u in a..y, √(2 * m * (E - V u))) (√(2 * m * (E - V x))) x ∧
      √(2 * m * (E - V x)) ^ 2 = 2 * m * (E - V x) := by
  constructor
  · have hc : Continuous fun u : ℝ => √(2 * m * (E - V u)) := by fun_prop
    exact (hc.integral_hasStrictDerivAt a x).hasDerivAt
  · exact Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))

/-- **§3.D, step (1) of Jacobi's theorem.** On the energy shell `m‖v‖²/2 + V = E` the Lagrangian
is `m‖v‖² - E`, and `m‖v‖² = ‖v‖ √(2m(E - V))`: the action is the length in Jacobi's metric
(times `√m`) minus `E` times the duration. -/
theorem jacobi_metric {F : Type*} [NormedAddCommGroup F] {m E V : ℝ} (hm : 0 < m) (v : F)
    (h : m / 2 * ‖v‖ ^ 2 + V = E) :
    m / 2 * ‖v‖ ^ 2 - V = m * ‖v‖ ^ 2 - E ∧ m * ‖v‖ ^ 2 = ‖v‖ * √(2 * m * (E - V)) := by
  constructor
  · linarith
  · rw [show 2 * m * (E - V) = (m * ‖v‖) ^ 2 by rw [← h]; ring,
      Real.sqrt_sq (by positivity)]
    ring

end Geometry

/-! ## §4. Resonances: complex deformation -/

section Deformation

/-- **§4.A, the decay of a resonance in the lesson's convention.** For `z = E_r - iΓ`,
`|e^{-izt/ħ}|² = e^{-2Γt/ħ}` (the convention `E - iΓ/2` is `QMPerturbation.resonance_decay`). -/
theorem resonance_width (Er Γ t ħ : ℝ) :
    ‖cexp (-(I * ((Er : ℂ) - I * Γ) * t / ħ))‖ ^ 2 = Real.exp (-(2 * Γ * t / ħ)) := by
  have e : -(I * ((Er : ℂ) - I * Γ) * t / ħ)
      = ((-(Γ * t / ħ) : ℝ) : ℂ) + ((-(Er * t / ħ) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination ((Γ : ℂ) * t / ħ) * Complex.I_sq
  rw [e, Complex.norm_exp, ← Real.exp_natCast_mul]
  congr 1
  simp
  ring

/-- **§4.B, dilations and the Laplacian** (on the line). For `U(θ)ψ(x) = e^{θ/2} ψ(e^θ x)` with
real `θ`: `(Uψ)' = e^θ U(ψ')` and `(Uψ)'' = e^{2θ} U(ψ'')`, that is `U Δ U⁻¹ = e^{-2θ} Δ`. -/
theorem dilation_laplacian {ψ ψ' ψ'' : ℝ → ℂ} (θ x : ℝ) (h1 : ∀ y, HasDerivAt ψ (ψ' y) y)
    (h2 : ∀ y, HasDerivAt ψ' (ψ'' y) y) :
    HasDerivAt (fun u : ℝ => (Real.exp (θ / 2) : ℂ) * ψ (Real.exp θ * u))
        (Real.exp θ * ((Real.exp (θ / 2) : ℂ) * ψ' (Real.exp θ * x))) x ∧
      HasDerivAt (fun u : ℝ => (Real.exp θ : ℂ) * ((Real.exp (θ / 2) : ℂ) * ψ' (Real.exp θ * u)))
        (Real.exp (2 * θ) * ((Real.exp (θ / 2) : ℂ) * ψ'' (Real.exp θ * x))) x := by
  have hin : HasDerivAt (fun u : ℝ => Real.exp θ * u) (Real.exp θ) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.exp θ)
  have k1 : HasDerivAt (fun u : ℝ => ψ (Real.exp θ * u)) (Real.exp θ • ψ' (Real.exp θ * x)) x :=
    (h1 (Real.exp θ * x)).scomp x hin
  have k2 : HasDerivAt (fun u : ℝ => ψ' (Real.exp θ * u)) (Real.exp θ • ψ'' (Real.exp θ * x)) x :=
    (h2 (Real.exp θ * x)).scomp x hin
  constructor
  · convert k1.const_mul (Real.exp (θ / 2) : ℂ) using 1
    rw [Complex.real_smul]
    ring
  · convert (k2.const_mul (Real.exp (θ / 2) : ℂ)).const_mul (Real.exp θ : ℂ) using 1
    rw [Complex.real_smul, show 2 * θ = θ + θ by ring, Real.exp_add]
    push_cast
    ring

/-- **§4.B, dilations are unitary** (on the line): `∫ |e^{θ/2} ψ(e^θ x)|² dx = ∫ |ψ|² dx`. -/
theorem dilation_unitary (ψ : ℝ → ℂ) (θ : ℝ) :
    ∫ x : ℝ, ‖(Real.exp (θ / 2) : ℂ) * ψ (Real.exp θ * x)‖ ^ 2 = ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  have e : ∀ x : ℝ, ‖(Real.exp (θ / 2) : ℂ) * ψ (Real.exp θ * x)‖ ^ 2
      = Real.exp θ * (fun y : ℝ => ‖ψ y‖ ^ 2) (Real.exp θ * x) := by
    intro x
    simp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ => ‖ψ y‖ ^ 2) (Real.exp θ),
    abs_of_pos (inv_pos.2 (Real.exp_pos θ)), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos θ).ne', one_mul]

/-- **§4.B, the dilated potential, and Coulomb's homogeneity.** `U(Vψ) = V(e^θ ·) Uψ`, and for
the Coulomb potential `V(e^θ x) = e^{-θ} V(x)`: together with `dilation_laplacian` this is the
lesson's `H_θ = e^{-2θ}(-Δ) - e^{-θ} α/|x|` for real `θ`. -/
theorem dilation_potential (V : ℝ → ℝ) (ψ : ℝ → ℂ) (α θ x : ℝ) :
    (Real.exp (θ / 2) : ℂ) * ((V (Real.exp θ * x) : ℂ) * ψ (Real.exp θ * x))
        = (V (Real.exp θ * x) : ℂ) * ((Real.exp (θ / 2) : ℂ) * ψ (Real.exp θ * x)) ∧
      -α / |Real.exp θ * x| = Real.exp (-θ) * (-α / |x|) := by
  constructor
  · ring
  · rw [abs_mul, abs_of_pos (Real.exp_pos θ), Real.exp_neg]
    ring

/-- **§4.B, the rotation of the continuous spectrum.** For `θ = iφ` with `0 < φ < π/2`, the
factor `e^{-2θ}` maps every `λ > 0` to a point of argument `-2φ`, in the lower half-plane:
`e^{-2θ}[0, ∞)` is the half-line rotated down by `2 Im θ`. -/
theorem spectrum_rotation {φ lam : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) (hl : 0 < lam) :
    Complex.arg (cexp (((-2 * φ : ℝ) : ℂ) * I) * lam) = -2 * φ ∧
      (cexp (((-2 * φ : ℝ) : ℂ) * I) * lam).im < 0 := by
  have e : cexp (((-2 * φ : ℝ) : ℂ) * I) * lam
      = (lam : ℂ) * (Complex.cos ((-2 * φ : ℝ) : ℂ) + Complex.sin ((-2 * φ : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I]
    ring
  constructor
  · rw [e]
    exact Complex.arg_mul_cos_add_sin_mul_I hl ⟨by linarith, by linarith [Real.pi_pos]⟩
  · have hs : 0 < Real.sin (2 * φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : Real.sin (-2 * φ) = -Real.sin (2 * φ) := by rw [neg_mul, Real.sin_neg]
    have him : (Complex.cos ((-2 * φ : ℝ) : ℂ) + Complex.sin ((-2 * φ : ℝ) : ℂ) * I).im
        = Real.sin (-2 * φ) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [e, Complex.im_ofReal_mul, him, h2]
    nlinarith [mul_pos hl hs]

/-- **§4.B, a real deformation does not move the spectrum** (for matrices): a conjugate
`U⁻¹ H U` has the characteristic polynomial of `H` (Mathlib's `Matrix.charpoly_units_conj'`). -/
theorem deformation_isospectral {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℂ)ˣ) (H : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)⁻¹ * H * (U : Matrix n n ℂ)).charpoly = H.charpoly :=
  Matrix.charpoly_units_conj' U H

/-- **§4.C, the resolvent of the deformed operator**, in any complex algebra: if `R (H - z) = 1`
and `U` is invertible, then `U R U⁻¹` is the resolvent of `U H U⁻¹` at the same `z`. -/
theorem resolvent_deformed {A : Type*} [Ring A] [Algebra ℂ A] (U Uinv H R : A) (z : ℂ)
    (h1 : Uinv * U = 1) (h2 : U * Uinv = 1) (hR : R * (H - z • (1 : A)) = 1) :
    (U * R * Uinv) * (U * H * Uinv - z • (1 : A)) = 1 := by
  have e : U * H * Uinv - z • (1 : A) = U * (H - z • (1 : A)) * Uinv := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, h2]
  rw [e]
  calc U * R * Uinv * (U * (H - z • (1 : A)) * Uinv)
      = U * R * (Uinv * U) * (H - z • (1 : A)) * Uinv := by simp only [mul_assoc]
    _ = U * (R * (H - z • (1 : A))) * Uinv := by rw [h1, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hR, mul_one, h2]

/-- **§4.C, the identity between matrix elements of the two resolvents** (for matrices and a
unitary `U`): `⟨UΨ, (U R U*) UΦ⟩ = ⟨Ψ, R Φ⟩`. -/
theorem matrix_element_deformed {n : Type*} [Fintype n] [DecidableEq n]
    (U R : Matrix n n ℂ) (hU : U.conjTranspose * U = 1) (Ψ Φ : n → ℂ) :
    star (U.mulVec Ψ) ⬝ᵥ (U * R * U.conjTranspose).mulVec (U.mulVec Φ) = star Ψ ⬝ᵥ R.mulVec Φ := by
  have e : U.conjTranspose * (U * R * U.conjTranspose * U) = R := by
    rw [Matrix.mul_assoc (U * R), hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    e, Matrix.dotProduct_mulVec]

/-- **§4.C, the Breit–Wigner shape.** Near a pole `z = E_r - iΓ`,
`|c/(E - z)|² = |c|²/((E - E_r)² + Γ²)`. -/
theorem breit_wigner (c : ℂ) (E Er Γ : ℝ) :
    ‖c / ((E : ℂ) - ((Er : ℂ) - I * Γ))‖ ^ 2 = ‖c‖ ^ 2 / ((E - Er) ^ 2 + Γ ^ 2) := by
  have e : (E : ℂ) - ((Er : ℂ) - I * Γ) = ((E - Er : ℝ) : ℂ) + (Γ : ℝ) * I := by
    push_cast
    ring
  rw [norm_div, div_pow, e, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- **§4.D, the toy integral where it converges.** For `λ > 0`,
`Z(λ) = ∫₀^∞ e^{-λa²/2} da = √(π/(2λ)) = (2λ/π)^{-1/2}`. -/
theorem toy_integral {lam : ℝ} (hl : 0 < lam) :
    ∫ a in Set.Ioi (0 : ℝ), Real.exp (-(lam / 2) * a ^ 2) = √(π / (2 * lam)) ∧
      √(π / (2 * lam)) = (2 * lam / π) ^ (-(1 / 2) : ℝ) := by
  constructor
  · rw [integral_gaussian_Ioi,
      show π / (lam / 2) = π / (2 * lam) * 2 ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  · rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]

/-- **§4.D, a real rescaling changes nothing.** For `λ > 0` and real `θ`,
`e^{-θ} ∫₀^∞ e^{-λ e^{-2θ} b²/2} db = ∫₀^∞ e^{-λa²/2} da`. -/
theorem toy_real_scaling {lam : ℝ} (hl : 0 < lam) (θ : ℝ) :
    Real.exp (-θ) * ∫ b in Set.Ioi (0 : ℝ), Real.exp (-(lam * Real.exp (-(2 * θ)) / 2) * b ^ 2)
      = ∫ a in Set.Ioi (0 : ℝ), Real.exp (-(lam / 2) * a ^ 2) := by
  have h1 : Real.exp (-(2 * θ)) = Real.exp (-θ) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hu : 0 < Real.exp (-θ) := Real.exp_pos _
  rw [integral_gaussian_Ioi, integral_gaussian_Ioi, h1]
  generalize Real.exp (-θ) = u at hu
  rw [show π / (lam * u ^ 2 / 2) = π / (lam / 2) / u ^ 2 by field_simp,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hu.le]
  field_simp

/-- **§4.D, the continuation of the toy integral to `λ < 0`.** For every complex `θ` with
`π/4 < Im θ < 3π/4` the rotated integral converges and
`e^{-θ} ∫₀^∞ e^{-λ e^{-2θ} b²/2} db = -i √(π/(2|λ|))`: it does not depend on `θ`, and it is
purely imaginary. (`θ = iπ/2` is the lesson's check.) -/
theorem toy_continuation {lam : ℝ} (hl : lam < 0) {θ : ℂ} (h1 : π / 4 < θ.im)
    (h2 : θ.im < 3 * π / 4) :
    cexp (-θ) * ∫ b in Set.Ioi (0 : ℝ), cexp (-((lam : ℂ) * cexp (-(2 * θ)) / 2) * (b : ℂ) ^ 2)
      = -I * (√(π / (2 * |lam|)) : ℂ) := by
  have hb : 0 < ((lam : ℂ) * cexp (-(2 * θ)) / 2).re := by
    have e : (lam : ℂ) * cexp (-(2 * θ)) / 2 = ((lam / 2 : ℝ) : ℂ) * cexp (-(2 * θ)) := by
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_re]
    have hc : Real.cos (-(2 * θ)).im < 0 := by
      have : (-(2 * θ)).im = -(2 * θ.im) := by simp
      rw [this, Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hp : 0 < Real.exp (-(2 * θ)).re := Real.exp_pos _
    nlinarith [mul_neg_of_pos_of_neg hp hc]
  have hlam : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne
  have hpos : 0 < |lam| := abs_pos.2 hl.ne
  have habs : ((|lam| : ℝ) : ℂ) = -(lam : ℂ) := by
    rw [abs_of_neg hl]
    push_cast
    ring
  rw [integral_gaussian_complex_Ioi hb]
  have e : (π : ℂ) / ((lam : ℂ) * cexp (-(2 * θ)) / 2)
      = ((2 * π / |lam| : ℝ) : ℂ) * cexp (2 * θ - π * I) := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_neg]
    push_cast
    rw [habs]
    have hne : cexp (2 * θ) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hlog : Complex.log (cexp (2 * θ - π * I)) = 2 * θ - π * I := by
    apply Complex.log_exp
    · simp
      linarith
    · simp
      linarith
  rw [e, cpow_half_pos_mul (by positivity) (Complex.exp_ne_zero _), hlog,
    show (2 * θ - π * I) / 2 = θ + -(π / 2 * I) by ring, Complex.exp_add, Complex.exp_neg θ,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I,
    show 2 * π / |lam| = π / (2 * |lam|) * 2 ^ 2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hne : cexp θ ≠ 0 := Complex.exp_ne_zero _
  generalize √(π / (2 * |lam|)) = r
  push_cast
  field_simp

/-- **§4.E, the rotation that confines the cubic potential.** With `θ = -iπ/3`,
`-C e^{3θ} x³ = C x³`. -/
theorem cubic_rotation (C x : ℂ) : -C * cexp (3 * (-(π / 3 * I))) * x ^ 3 = C * x ^ 3 := by
  rw [show (3 : ℂ) * (-(π / 3 * I)) = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

section
open NormedSpace

/-- **§4.E, Proposition 17.2 for matrices.** The trace of `e^{-βH}` does not change when `H` is
conjugated: `Tr e^{-β U⁻¹HU} = Tr e^{-βH}` (the exponential of a conjugate is the conjugate of
the exponential, and the trace is cyclic). -/
theorem trace_deformed {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℂ)ˣ) (H : Matrix n n ℂ) (β : ℂ) :
    (exp (-β • ((↑U⁻¹ : Matrix n n ℂ) * H * (↑U : Matrix n n ℂ)))).trace
      = (exp (-β • H)).trace := by
  have e : -β • ((↑U⁻¹ : Matrix n n ℂ) * H * (↑U : Matrix n n ℂ))
      = (↑U⁻¹ : Matrix n n ℂ) * (-β • H) * (↑U : Matrix n n ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.exp_units_conj', Matrix.trace_units_conj']

end

/-- **§4.E, energy and width from a complex partition function.** For `Re Z > 0` and
`F = -(1/β) ln Z`: `Re F = -(1/β) ln |Z|`, `-Im F = (1/β) arg Z`, and `tan(arg Z) = Im Z/Re Z`,
so for `|Im Z| ≪ Re Z` the width is `Γ ≈ (1/β) Im Z/Re Z`. -/
theorem width_from_partition {Z : ℂ} (β : ℝ) :
    ((-(1 / β : ℝ) : ℂ) * Complex.log Z).re = -(1 / β) * Real.log ‖Z‖ ∧
      -((-(1 / β : ℝ) : ℂ) * Complex.log Z).im = 1 / β * Complex.arg Z ∧
      Real.tan (Complex.arg Z) = Z.im / Z.re := by
  refine ⟨?_, ?_, Complex.tan_arg Z⟩
  · rw [show (-(1 / β : ℝ) : ℂ) = ((-(1 / β) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.log_re]
  · rw [show (-(1 / β : ℝ) : ℂ) = ((-(1 / β) : ℝ) : ℂ) by push_cast; ring,
      Complex.im_ofReal_mul, Complex.log_im]
    ring

end Deformation

/-! ## §5. Instantons, temperature and quantization of resonances -/

section Instantons

/-- **§3.B and §5.A, the conserved energy of the Euclidean motion.** If `φ'' = V'(φ)` (Newton's
law in the inverted potential), then `φ'²/2 - V(φ)` has derivative zero. -/
theorem euclidean_energy {φ φ' V : ℝ → ℝ} {φ'' V' s : ℝ} (h1 : HasDerivAt φ (φ' s) s)
    (h2 : HasDerivAt φ' φ'' s) (hV : HasDerivAt V V' (φ s)) (heq : φ'' = V') :
    HasDerivAt (fun u : ℝ => φ' u ^ 2 / 2 - V (φ u)) 0 s := by
  have h : HasDerivAt (fun u : ℝ => φ' u ^ 2 / 2 - V (φ u))
      ((2 : ℕ) * φ' s ^ (2 - 1) * φ'' / 2 - V' * φ' s) s :=
    ((h2.pow 2).div_const 2).sub (hV.comp s h1)
  convert h using 1
  rw [heq]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- **§5.C, the zero mode.** If `φ'' = V'(φ)` along the whole path, then the velocity `ξ = φ'`
solves the linearized equation `ξ'' = V''(φ) ξ`, that is `S_e''(φ) φ' = 0` for
`S_e'' = -∂ₛ² + V''(φ)`. -/
theorem zero_mode {φ φ' φ'' V' : ℝ → ℝ} {V'' s : ℝ} (h1 : HasDerivAt φ (φ' s) s)
    (hV' : HasDerivAt V' V'' (φ s)) (heq : ∀ u, φ'' u = V' (φ u)) :
    HasDerivAt φ'' (V'' * φ' s) s := by
  rw [show φ'' = fun u => V' (φ u) from funext heq]
  exact hV'.comp s h1

/-- The cubic well of the worked example (§5.A, `m = 1`): `V(x) = Ω² x² (1 - x/a)/2`. -/
noncomputable def cubicV (Ω a x : ℝ) : ℝ := Ω ^ 2 * x ^ 2 * (1 - x / a) / 2

/-- The first two derivatives of the cubic well. -/
theorem cubic_derivs (Ω a x : ℝ) :
    HasDerivAt (cubicV Ω a) (Ω ^ 2 * x - 3 * Ω ^ 2 * x ^ 2 / (2 * a)) x ∧
      HasDerivAt (fun u : ℝ => Ω ^ 2 * u - 3 * Ω ^ 2 * u ^ 2 / (2 * a))
        (Ω ^ 2 - 3 * Ω ^ 2 * x / a) x := by
  constructor
  · show HasDerivAt (fun u : ℝ => Ω ^ 2 * u ^ 2 * (1 - u / a) / 2) _ x
    convert ((((hasDerivAt_pow 2 x).const_mul (Ω ^ 2)).mul
      (((hasDerivAt_id' x).div_const a).const_sub 1)).div_const 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · convert ((hasDerivAt_id' x).const_mul (Ω ^ 2)).sub
      (((hasDerivAt_pow 2 x).const_mul (3 * Ω ^ 2)).div_const (2 * a)) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- **§5.A, the worked example: the barrier of the cubic well.** `V(0) = V(a) = 0`, `V''(0) = Ω²`;
the top is at `x = 2a/3`, where `V' = 0`, `V = 2Ω²a²/27` and `V'' = -Ω²` (so `Ω_max = Ω` in the
crossover formula of §5.B). -/
theorem cubic_barrier (Ω : ℝ) {a : ℝ} (ha : a ≠ 0) :
    cubicV Ω a 0 = 0 ∧ cubicV Ω a a = 0 ∧ Ω ^ 2 - 3 * Ω ^ 2 * 0 / a = Ω ^ 2 ∧
      Ω ^ 2 * (2 * a / 3) - 3 * Ω ^ 2 * (2 * a / 3) ^ 2 / (2 * a) = 0 ∧
      cubicV Ω a (2 * a / 3) = 2 / 27 * Ω ^ 2 * a ^ 2 ∧
      Ω ^ 2 - 3 * Ω ^ 2 * (2 * a / 3) / a = -Ω ^ 2 := by
  unfold cubicV
  refine ⟨by simp, by simp [div_self ha], by simp, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- The bounce of the cubic well: `ω_b(s) = a / cosh²(Ωs/2)`. -/
noncomputable def bounce (Ω a s : ℝ) : ℝ := a / Real.cosh (Ω / 2 * s) ^ 2

/-- The velocity of the bounce. -/
noncomputable def bounceVel (Ω a s : ℝ) : ℝ :=
  -(a * Ω * Real.sinh (Ω / 2 * s)) / Real.cosh (Ω / 2 * s) ^ 3

/-- **§5.A, the bounce of the cubic well, explicitly.** `ω_b(s) = a/cosh²(Ωs/2)` has the velocity
`bounceVel`, solves the Euclidean equation `ω_b'' = V'(ω_b)`, has zero Euclidean energy,
`ω_b'²/2 = V(ω_b)`, and turns at `ω_b(0) = a`. -/
theorem bounce_solves (Ω : ℝ) {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (bounce Ω a) (bounceVel Ω a s) s ∧
      HasDerivAt (bounceVel Ω a)
        (Ω ^ 2 * bounce Ω a s - 3 * Ω ^ 2 * bounce Ω a s ^ 2 / (2 * a)) s ∧
      bounceVel Ω a s ^ 2 / 2 = cubicV Ω a (bounce Ω a s) ∧ bounce Ω a 0 = a := by
  have hc := hasDerivAt_cosh_mul (Ω / 2) s
  have hs := hasDerivAt_sinh_mul (Ω / 2) s
  have hc0 : Real.cosh (Ω / 2 * s) ≠ 0 := (Real.cosh_pos _).ne'
  have hcs : Real.cosh (Ω / 2 * s) ^ 2 - Real.sinh (Ω / 2 * s) ^ 2 - 1 = 0 := by
    rw [Real.cosh_sq]
    ring
  refine ⟨?_, ?_, ?_, by simp [bounce]⟩
  · show HasDerivAt (fun u : ℝ => a / Real.cosh (Ω / 2 * u) ^ 2) _ s
    convert (hasDerivAt_const s a).div (hc.pow 2) (pow_ne_zero 2 hc0) using 1
    unfold bounceVel
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    field_simp
    ring
  · show HasDerivAt (fun u : ℝ => -(a * Ω * Real.sinh (Ω / 2 * u)) / Real.cosh (Ω / 2 * u) ^ 3)
      _ s
    have h := ((hs.const_mul (a * Ω)).neg).div (hc.pow 3) (pow_ne_zero 3 hc0)
    convert h using 1
    unfold bounce
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply, Pi.neg_apply]
    generalize Real.cosh (Ω / 2 * s) = c at hc0 hcs
    generalize Real.sinh (Ω / 2 * s) = sh at hcs
    have key : Ω ^ 2 * (a / c ^ 2) - 3 * Ω ^ 2 * (a / c ^ 2) ^ 2 / (2 * a)
        - (-(a * Ω * (Ω / 2 * c)) * c ^ 3 - -(a * Ω * sh) * (3 * c ^ 2 * (Ω / 2 * sh)))
            / (c ^ 3) ^ 2
        = 3 * a * Ω ^ 2 * (c ^ 2 - sh ^ 2 - 1) / (2 * c ^ 4) := by
      field_simp
      ring
    rw [hcs, mul_zero, zero_div, sub_eq_zero] at key
    exact key
  · unfold bounceVel bounce cubicV
    generalize Real.cosh (Ω / 2 * s) = c at hc0 hcs
    generalize Real.sinh (Ω / 2 * s) = sh at hcs
    have key : (-(a * Ω * sh) / c ^ 3) ^ 2 / 2 - Ω ^ 2 * (a / c ^ 2) ^ 2 * (1 - a / c ^ 2 / a) / 2
        = -(a ^ 2 * Ω ^ 2 * (c ^ 2 - sh ^ 2 - 1)) / (2 * c ^ 6) := by
      field_simp
      ring
    rw [hcs, mul_zero, neg_zero, zero_div, sub_eq_zero] at key
    exact key

/-- **§5.C, the zero mode of the bounce has exactly one zero**: `ω_b'(s) = 0` only at the turning
point `s = 0`. By Sturm–Liouville theory (not formalized here) this is why the bounce has exactly
one negative mode. -/
theorem bounce_turning {Ω a : ℝ} (hΩ : Ω ≠ 0) (ha : a ≠ 0) (s : ℝ) :
    bounceVel Ω a s = 0 ↔ s = 0 := by
  unfold bounceVel
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 3 (Real.cosh_pos _).ne'), neg_eq_zero,
    mul_eq_zero, or_iff_right (mul_ne_zero ha hΩ), Real.sinh_eq_zero, mul_eq_zero,
    or_iff_right (div_ne_zero hΩ two_ne_zero)]

/-- **§5.A, the action of the bounce of the cubic well.**
`S_b = 2 ∫₀ᵃ √(2V(x)) dx = (8/15) Ω a²`, and with the barrier height `ΔV = 2Ω²a²/27` this is
`(36/5) ΔV/Ω`. -/
theorem bounce_action {Ω a : ℝ} (hΩ : 0 < Ω) (ha : 0 < a) :
    2 * ∫ x in (0 : ℝ)..a, √(2 * cubicV Ω a x) = 8 / 15 * Ω * a ^ 2 ∧
      8 / 15 * Ω * a ^ 2 = 36 / 5 * (2 / 27 * Ω ^ 2 * a ^ 2) / Ω := by
  constructor
  · have hd : ∀ x ∈ Set.Ioo (0 : ℝ) a,
        HasDerivAt (fun u : ℝ => -(Ω * a ^ 2) * (2 / 3 * (u / a * ((1 - u / a) * √(1 - u / a)))
          + 4 / 15 * ((1 - u / a) ^ 2 * √(1 - u / a)))) (√(2 * cubicV Ω a x)) x := by
      intro x hx
      have hw0 : 0 < 1 - x / a := by
        rw [sub_pos, div_lt_one ha]
        exact hx.2
      have hw : HasDerivAt (fun u : ℝ => 1 - u / a) (-(1 / a)) x :=
        ((hasDerivAt_id' x).div_const a).const_sub 1
      have hr := hw.sqrt hw0.ne'
      have t1 := ((hasDerivAt_id' x).div_const a).mul (hw.mul hr)
      have t2 := (hw.pow 2).mul hr
      have hG := ((t1.const_mul (2 / 3)).add (t2.const_mul (4 / 15))).const_mul (-(Ω * a ^ 2))
      convert hG using 1
      have hL : √(2 * cubicV Ω a x) = Ω * x * √(1 - x / a) := by
        unfold cubicV
        rw [show 2 * (Ω ^ 2 * x ^ 2 * (1 - x / a) / 2) = (Ω * x) ^ 2 * (1 - x / a) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hΩ.le hx.1.le)]
      rw [hL]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.mul_apply]
      have hr2 : √(1 - x / a) ^ 2 = 1 - x / a := Real.sq_sqrt hw0.le
      have hr0 : √(1 - x / a) ≠ 0 := (Real.sqrt_pos.2 hw0).ne'
      generalize √(1 - x / a) = r at hr2 hr0
      have hx' : x = a * (1 - r ^ 2) := by
        rw [hr2]
        field_simp
        ring
      rw [← hr2, hx']
      field_simp
      ring
    have hcont : Continuous fun u : ℝ => -(Ω * a ^ 2) * (2 / 3 * (u / a * ((1 - u / a) *
        √(1 - u / a))) + 4 / 15 * ((1 - u / a) ^ 2 * √(1 - u / a))) := by
      fun_prop
    have hint : Continuous fun x : ℝ => √(2 * cubicV Ω a x) := by
      unfold cubicV
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont.continuousOn hd
      (hint.intervalIntegrable _ _)]
    simp [div_self ha.ne']
    ring
  · field_simp
    ring

/-- **§5.A, the numbers of the worked example.** `e^{-36}` lies between `2.3·10⁻¹⁶` and
`2.4·10⁻¹⁶`, and `e^{3.6}` between `36` and `37`. -/
theorem tunnelling_numbers :
    (2.3e-16 : ℝ) < Real.exp (-36) ∧ Real.exp (-36) < 2.4e-16 ∧
      36 < Real.exp 3.6 ∧ Real.exp 3.6 < 37 := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have h36 : Real.exp 36 = Real.exp 1 ^ 36 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h5 : Real.exp 3.6 ^ 5 = Real.exp 1 ^ 18 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  have a1 : (2.7182818283 : ℝ) ^ 36 < Real.exp 1 ^ 36 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have a2 : Real.exp 1 ^ 36 < (2.7182818286 : ℝ) ^ 36 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  have b1 : (2.7182818283 : ℝ) ^ 18 < Real.exp 1 ^ 18 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have b2 : Real.exp 1 ^ 18 < (2.7182818286 : ℝ) ^ 18 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  have hpos : 0 < Real.exp 1 ^ 36 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.exp_neg, h36, lt_inv_comm₀ (by norm_num) hpos]
    exact a2.trans (by norm_num)
  · rw [Real.exp_neg, h36, inv_lt_comm₀ hpos (by norm_num)]
    exact lt_trans (by norm_num) a1
  · by_contra h
    have h' : Real.exp 3.6 ≤ 36 := not_lt.1 h
    have := pow_le_pow_left₀ (Real.exp_pos _).le h' 5
    rw [h5] at this
    have : (2.7182818283 : ℝ) ^ 18 < 36 ^ 5 := b1.trans_le this
    norm_num at this
  · by_contra h
    have h' : (37 : ℝ) ≤ Real.exp 3.6 := not_lt.1 h
    have := pow_le_pow_left₀ (by norm_num) h' 5
    rw [h5] at this
    have : (37 : ℝ) ^ 5 < 2.7182818286 ^ 18 := this.trans_lt b2
    norm_num at this

/-- **§5.B, the crossover period.** The small oscillations in `-V` about the barrier top,
`ξ'' = -Ω_max² ξ` (solved by `cos Ω_max s`, see `jacobi_oscillator`), are `τ`-periodic exactly
when `Ω_max τ` is a multiple of `2π`: the shortest period is `τ_c = 2π/Ω_max`. -/
theorem crossover_period (Ω τ : ℝ) :
    (∀ s : ℝ, Real.cos (Ω * (s + τ)) = Real.cos (Ω * s)) ↔ ∃ n : ℤ, Ω * τ = n * (2 * π) := by
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add, mul_zero, Real.cos_zero, Real.cos_eq_one_iff] at h0
    obtain ⟨n, hn⟩ := h0
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩ s
    rw [mul_add, hn, Real.cos_add_int_mul_two_pi]

/-- **§5.B, the optimal energy of thermally assisted tunnelling.** The exponent
`-E/T - S(E)/ħ` has the derivative `-(1/T + S'(E)/ħ)`: it is stationary where
`1/T + S'(E)/ħ = 0`. -/
theorem optimal_energy {S : ℝ → ℝ} {S' E : ℝ} (T ħ : ℝ) (hS : HasDerivAt S S' E) :
    HasDerivAt (fun e : ℝ => -e / T - S e / ħ) (-(1 / T + S' / ħ)) E := by
  convert ((hasDerivAt_id' E).neg.div_const T).sub (hS.div_const ħ) using 1
  ring

/-- **§5.C, the virial identity on the bounce of the cubic well.** With `u = tanh(ΩR/2)`,
`∫_{-R}^{R} ω_b'² ds = 4a²Ω (u³/3 - u⁵/5)`, and as `R → ∞` this tends to `(8/15) Ω a² = S_b`
(`bounce_action`): `S_b = ∫ ω_b'² ds`, the squared norm of the zero mode. -/
theorem bounce_virial {Ω : ℝ} (hΩ : 0 < Ω) (a : ℝ) :
    (∀ R : ℝ, ∫ s in (-R)..R, bounceVel Ω a s ^ 2
        = 4 * a ^ 2 * Ω * (Real.tanh (Ω / 2 * R) ^ 3 / 3 - Real.tanh (Ω / 2 * R) ^ 5 / 5)) ∧
      Tendsto (fun R : ℝ => ∫ s in (-R)..R, bounceVel Ω a s ^ 2) atTop
        (𝓝 (8 / 15 * Ω * a ^ 2)) := by
  have hint : ∀ R : ℝ, ∫ s in (-R)..R, bounceVel Ω a s ^ 2
      = 4 * a ^ 2 * Ω * (Real.tanh (Ω / 2 * R) ^ 3 / 3 - Real.tanh (Ω / 2 * R) ^ 5 / 5) := by
    intro R
    have hd : ∀ s ∈ Set.uIcc (-R) R,
        HasDerivAt (fun u : ℝ => 2 * a ^ 2 * Ω *
          ((Real.sinh (Ω / 2 * u) / Real.cosh (Ω / 2 * u)) ^ 3 / 3
            - (Real.sinh (Ω / 2 * u) / Real.cosh (Ω / 2 * u)) ^ 5 / 5))
          (bounceVel Ω a s ^ 2) s := by
      intro s _
      have hc := hasDerivAt_cosh_mul (Ω / 2) s
      have hs := hasDerivAt_sinh_mul (Ω / 2) s
      have hc0 : Real.cosh (Ω / 2 * s) ≠ 0 := (Real.cosh_pos _).ne'
      have hcs : Real.cosh (Ω / 2 * s) ^ 2 - Real.sinh (Ω / 2 * s) ^ 2 = 1 := by
        rw [Real.cosh_sq]
        ring
      have hu := hs.div hc hc0
      have h := ((((hu.pow 3).div_const 3).sub ((hu.pow 5).div_const 5)).const_mul
        (2 * a ^ 2 * Ω))
      convert h using 1
      unfold bounceVel
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.div_apply]
      generalize Real.cosh (Ω / 2 * s) = c at hc0 hcs
      generalize Real.sinh (Ω / 2 * s) = sh at hcs
      have key : (-(a * Ω * sh) / c ^ 3) ^ 2
          - 2 * a ^ 2 * Ω * (3 * (sh / c) ^ 2 * ((Ω / 2 * c * c - sh * (Ω / 2 * sh)) / c ^ 2) / 3
              - 5 * (sh / c) ^ 4 * ((Ω / 2 * c * c - sh * (Ω / 2 * sh)) / c ^ 2) / 5)
          = a ^ 2 * Ω ^ 2 * sh ^ 2 * (1 - (c ^ 2 - sh ^ 2) ^ 2) / c ^ 6 := by
        field_simp
      rw [hcs, one_pow, sub_self, mul_zero, zero_div, sub_eq_zero] at key
      exact key
    have hcont : Continuous fun s : ℝ => bounceVel Ω a s ^ 2 := by
      unfold bounceVel
      have : ∀ s : ℝ, Real.cosh (Ω / 2 * s) ^ 3 ≠ 0 := fun s =>
        pow_ne_zero 3 (Real.cosh_pos _).ne'
      fun_prop (disch := assumption)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp only [mul_neg, Real.sinh_neg, Real.cosh_neg, Real.tanh_eq_sinh_div_cosh]
    ring
  refine ⟨hint, ?_⟩
  have ht : Tendsto (fun R : ℝ => Real.tanh (Ω / 2 * R)) atTop (𝓝 1) := by
    have he : Tendsto (fun R : ℝ => Real.exp (-(Ω * R))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => -Ω * R) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      refine (Real.tendsto_exp_atBot.comp h1).congr fun R => ?_
      simp only [Function.comp]
      congr 1
      ring
    have h2 : Tendsto (fun R : ℝ => (1 - Real.exp (-(Ω * R))) / (1 + Real.exp (-(Ω * R)))) atTop
        (𝓝 ((1 - 0) / (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num)
    rw [sub_zero, add_zero, div_one] at h2
    refine h2.congr fun R => ?_
    rw [Real.tanh_eq, show -(Ω * R) = -(Ω / 2 * R) + -(Ω / 2 * R) by ring, Real.exp_add,
      Real.exp_neg]
    have : Real.exp (Ω / 2 * R) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hlim := ((((ht.pow 3).div_const 3).sub ((ht.pow 5).div_const 5)).const_mul
    (4 * a ^ 2 * Ω))
  have e : 4 * a ^ 2 * Ω * ((1 : ℝ) ^ 3 / 3 - (1 : ℝ) ^ 5 / 5) = 8 / 15 * Ω * a ^ 2 := by ring
  rw [e] at hlim
  exact hlim.congr fun R => (hint R).symm

/-- **§5.D, the sum over orbit words** as two nested geometric series: for `‖y‖ < 1`,
`Σ_m yᵐ = (1 - y)⁻¹`, and for `‖x (1 - y)⁻¹‖ < 1`,
`Σ_n x (x (1 - y)⁻¹)ⁿ = x (1 - y)/(1 - y - x)`, with `x = e^{iW₁/ħ}`, `y = e^{-W₂/ħ}`. (For the
lesson's `x` of modulus one the outer series is formal.) -/
theorem orbit_word_sum {x y : ℂ} (hy : ‖y‖ < 1) (hx : ‖x * (1 - y)⁻¹‖ < 1) :
    HasSum (fun m : ℕ => y ^ m) (1 - y)⁻¹ ∧
      HasSum (fun n : ℕ => x * (x * (1 - y)⁻¹) ^ n) (x * (1 - y) / (1 - y - x)) := by
  refine ⟨hasSum_geometric_of_norm_lt_one hy, ?_⟩
  have h1 : 1 - y ≠ 0 := by
    intro h
    have : y = 1 := by linear_combination -h
    rw [this, norm_one] at hy
    exact lt_irrefl _ hy
  have h2 : 1 - y - x ≠ 0 := by
    intro h
    have : x * (1 - y)⁻¹ = 1 := by
      rw [show x = 1 - y by linear_combination -h]
      exact mul_inv_cancel₀ h1
    rw [this, norm_one] at hx
    exact lt_irrefl _ hx
  have h := (hasSum_geometric_of_norm_lt_one hx).mul_left x
  convert h using 1
  have h3 : 1 - x * (1 - y)⁻¹ ≠ 0 := by
    have : 1 - x * (1 - y)⁻¹ = (1 - y - x) / (1 - y) := by field_simp
    rw [this]
    exact div_ne_zero h2 h1
  field_simp

/-- **§5.D, the pole of the summed series to first order.** With `e^{iW₁(E)/ħ}` replaced by
`1 + i w (E - E₀)/ħ` (`w = ∂W₁/∂E`, `W₁(E₀) = 2πħn`) and `y = e^{-W₂(E₀)/ħ}`, the denominator
`1 - y - e^{iW₁/ħ}` vanishes exactly at `E = E₀ + i ħ y/w`: the distance from the real axis is
the lesson's `ΔE = ħ y/w`; in this simplified series the pole comes out above the axis. -/
theorem resonance_pole_linear {ħ w : ℝ} (hħ : ħ ≠ 0) (hw : w ≠ 0) (y E₀ : ℝ) (E : ℂ) :
    1 - (y : ℂ) - (1 + I * w * (E - E₀) / ħ) = 0 ↔ E = E₀ + I * ((ħ * y / w : ℝ) : ℂ) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have e : I * (w : ℂ) * (I * ((ħ * y / w : ℝ) : ℂ)) = -((y : ℂ) * ħ) := by
    push_cast
    rw [show I * (w : ℂ) * (I * ((ħ : ℂ) * y / w)) = (I * I) * (ħ * y) * (w / w) by ring,
      Complex.I_mul_I, div_self hw']
    ring
  constructor
  · intro h
    have h' : I * w * (E - E₀) / ħ = -(y : ℂ) := by linear_combination -h
    rw [div_eq_iff hħ'] at h'
    have h2 : I * (w : ℂ) * (E - E₀) = I * (w : ℂ) * (I * ((ħ * y / w : ℝ) : ℂ)) := by
      rw [e, h']
      ring
    have h3 := mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hw') h2
    linear_combination h3
  · intro h
    rw [h, add_sub_cancel_left, e]
    field_simp
    ring

end Instantons

end QMSemiclassics
