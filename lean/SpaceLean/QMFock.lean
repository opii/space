import Mathlib

/-!
# Mean fields and second quantization (lesson `qm_mean_field_fock`)

Gustafson & Sigal, *Mathematical Concepts of Quantum Mechanics*, chapters 14 and 20, as far as a
computer can follow them today. Mathlib has no Fock space as a Hilbert space and no nonlinear
Schrödinger equation, so every statement here is of one of three honest kinds: an identity in an
abstract algebra (a ring with elements `a`, `c` that satisfy the commutation relations, `c` in the
role of `a*`), a statement about a finite model (a finite set of sites in place of `ℝ³`, matrices
in place of operators), or a computation with explicit functions.

* **Commutation relations**: from `[a, a*] = 1` alone, `[a, (a*)ⁿ] = n (a*)ⁿ⁻¹`, the ladder
  relation, `(a*)ⁿ Ω` as an eigenvector of the number operator and its norm `√n!`; a model on
  polynomials (`a = d/dX`, `a* = X`).
* **Second quantization**: `dΓ(b) = ∑ bᵢⱼ aᵢ* aⱼ` is a homomorphism of Lie algebras for any
  finite family of bosonic modes; its spectrum by occupation numbers.
* **Fermions**: the anticommutation relations on matrices (one mode, and two modes by Jordan and
  Wigner), the number operator as a projection, the norm identity that bounds the fields; Slater
  determinants and the counting of states.
* **Mean field**: the energy of a product state of two particles, the exchange term, the density
  matrix of orbitals and of two bosons; conservation of the number and of the energy for the
  discrete Gross–Pitaevskii equation, its stationary states and the multiplier.
* **Classical limit**: the rescaled fields with `[ψ, ψ*] = g`, Wick's formula on one example, the
  Poisson distribution of a coherent state.
* **Ideal Bose gas**: the geometric series of one mode and the Bose–Einstein distribution, the
  logarithmic derivatives of the partition function, `E = (3/2) PV`, the critical temperature and
  the condensate fraction; the series of `ζ(3/2)` converges and the harmonic series does not.
-/

open Matrix Complex ComplexConjugate

namespace QMFock

/-! ### §2.B, §2.C, §2.F: the canonical commutation relations as algebra -/

section CCR

variable {R : Type*} [Ring R]

/-- §2.J. The two Leibniz rules of the commutator calculus:
`[AB, C] = A[B, C] + [A, C]B` and `[AB, C] = A[B, C]₊ - [A, C]₊B`. -/
theorem leibniz (A B C : R) :
    A * B * C - C * (A * B) = A * (B * C - C * B) + (A * C - C * A) * B ∧
    A * B * C - C * (A * B) = A * (B * C + C * B) - (A * C + C * A) * B := by
  constructor <;> noncomm_ring

/-- §2.C. From `[a, a*] = 1` alone: `[a, (a*)ⁿ] = n (a*)ⁿ⁻¹`. -/
theorem ccr_pow (a c : R) (h : a * c - c * a = 1) (n : ℕ) :
    a * c ^ n - c ^ n * a = n • c ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : a * c ^ (k + 1) - c ^ (k + 1) * a
        = (a * c ^ k - c ^ k * a) * c + c ^ k * (a * c - c * a) := by
      rw [pow_succ]; noncomm_ring
    rw [e, ih, h, mul_one, Nat.add_sub_cancel]
    rcases k with _ | j
    · simp
    · rw [Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ]
      simp only [succ_nsmul]

/-- §2.C. The number operator `N = a* a` and the creation operator: `[N, a*] = a*`, and
`[N, a] = -a`. -/
theorem number_comm (a c : R) (h : a * c - c * a = 1) :
    c * a * c - c * (c * a) = c ∧ c * a * a - a * (c * a) = -a := by
  constructor
  · have : c * a * c - c * (c * a) = c * (a * c - c * a) := by noncomm_ring
    rw [this, h, mul_one]
  · have : c * a * a - a * (c * a) = -((a * c - c * a) * a) := by noncomm_ring
    rw [this, h, one_mul]

/-- §2.F, sanity check. The ladder relation `N a* = a* (N + 1)`. -/
theorem ladder (a c : R) (h : a * c - c * a = 1) : c * a * c = c * (c * a + 1) := by
  have : c * a * c = c * (c * a) + c * (a * c - c * a) := by noncomm_ring
  rw [this, h, mul_add]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- §2.F, sanity check. If `N φ = n φ`, then `N (a* φ) = (n + 1) a* φ`: creation raises the
occupation number by one. -/
theorem ladder_step (a c : R) (h : a * c - c * a = 1) (φ : M) (n : ℕ)
    (hφ : (c * a) • φ = n • φ) : (c * a) • (c • φ) = (n + 1) • (c • φ) := by
  rw [← mul_smul, ladder a c h, mul_smul, add_smul, one_smul, hφ, smul_add, add_smul, one_smul,
    smul_comm]

/-- §2.C. On a vacuum (`a Ω = 0`), `a (a*)ⁿ Ω = n (a*)ⁿ⁻¹ Ω`. -/
theorem annihilate_pow (a c : R) (h : a * c - c * a = 1) (Ω : M) (hΩ : a • Ω = 0) (n : ℕ) :
    a • (c ^ n • Ω) = n • (c ^ (n - 1) • Ω) := by
  have e : a * c ^ n = c ^ n * a + n • c ^ (n - 1) := by
    rw [← ccr_pow a c h n]; abel
  rw [← mul_smul, e, add_smul, mul_smul, hΩ, smul_zero, zero_add, smul_assoc]

/-- §2.C, §2.F. On a vacuum, `(a*)ⁿ Ω` is an eigenvector of the number operator with the
eigenvalue `n`. -/
theorem number_eigen (a c : R) (h : a * c - c * a = 1) (Ω : M) (hΩ : a • Ω = 0) (n : ℕ) :
    (c * a) • (c ^ n • Ω) = n • (c ^ n • Ω) := by
  rw [mul_smul, annihilate_pow a c h Ω hΩ n, smul_comm, ← mul_smul]
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel, ← pow_succ']

/-- §2.C, one particle. If `[a(g), a*(f)] = s` (the number `⟨g, f⟩`, here an element `s` of the
ring) and `a(g) Ω = 0`, then `a(g) a*(f) Ω = s Ω` and `a*(f) a(g) Ω = 0`. -/
theorem one_particle (ag cf s : R) (h : ag * cf - cf * ag = s) (Ω : M) (hΩ : ag • Ω = 0) :
    ag • (cf • Ω) = s • Ω ∧ cf • (ag • Ω) = 0 := by
  refine ⟨?_, by rw [hΩ, smul_zero]⟩
  have e : ag * cf = cf * ag + s := by rw [← h]; abel
  rw [← mul_smul, e, add_smul, mul_smul, hΩ, smul_zero, zero_add]

end CCR

/-! ### §2.B: a model of one bosonic mode, and the norm `n!` -/

section Model

open Polynomial in
/-- §2.B, §2.C. The relation `[a, a*] = 1` has no solution in matrices, but it has one on
polynomials: `a = d/dX` and `a* = X·` (the Fock space of one mode before completion). -/
theorem ccr_polynomial (p : ℂ[X]) : derivative (X * p) - X * derivative p = p := by
  rw [derivative_mul, derivative_X, one_mul]; ring

open Polynomial in
/-- §2.C. In the polynomial model the vacuum is `1`, `(a*)ⁿ Ω = Xⁿ`, and the number operator
`X d/dX` multiplies `Xⁿ` by `n`. -/
theorem number_polynomial (n : ℕ) :
    derivative (1 : ℂ[X]) = 0 ∧ X * derivative (X ^ n : ℂ[X]) = (n : ℂ[X]) * X ^ n := by
  refine ⟨derivative_one, ?_⟩
  rcases n with _ | k
  · simp
  · rw [derivative_X_pow, Nat.add_sub_cancel, pow_succ]
    simp only [map_natCast]
    ring

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real part of `⟨x, x⟩` is `‖x‖²` (Mathlib's `inner_self_eq_norm_sq`, for `ℂ`). -/
theorem inner_self_re (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- §2.C. Let `c` be adjoint to `a` (`⟨c x, y⟩ = ⟨x, a y⟩`), `[a, c] = 1` and `a Ω = 0`. Then
`‖cⁿ Ω‖² = n! ‖Ω‖²`: this is why the Hartree state is `(a*)ⁿ Ω / √n!`. -/
theorem norm_sq_pow_vacuum (a c : Module.End ℂ E) (hadj : ∀ x y, ⟪c x, y⟫_ℂ = ⟪x, a y⟫_ℂ)
    (h : a * c - c * a = 1) (Ω : E) (hΩ : a Ω = 0) (n : ℕ) :
    ‖(c ^ n) Ω‖ ^ 2 = (n.factorial : ℝ) * ‖Ω‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : a ((c ^ (k + 1)) Ω) = (k + 1 : ℕ) • (c ^ k) Ω := by
      have := annihilate_pow (M := E) a c h Ω hΩ (k + 1)
      simpa using this
    have hc : (c ^ (k + 1)) Ω = c ((c ^ k) Ω) := by rw [pow_succ']; rfl
    have key : ⟪(c ^ (k + 1)) Ω, (c ^ (k + 1)) Ω⟫_ℂ = ((k + 1 : ℕ) : ℂ) * ⟪(c ^ k) Ω, (c ^ k) Ω⟫_ℂ := by
      conv_lhs => rw [hc]
      rw [hadj, ← hc, e, ← Nat.cast_smul_eq_nsmul ℂ, inner_smul_right]
    have key' : ‖(c ^ (k + 1)) Ω‖ ^ 2 = ((k + 1 : ℕ) : ℝ) * ‖(c ^ k) Ω‖ ^ 2 := by
      have hr := congrArg Complex.re key
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        inner_self_re] at hr
      exact hr
    rw [key', ih, Nat.factorial_succ]
    push_cast
    ring

/-- §2.C, unboundedness ("Bose enhancement"). For a normalized vacuum the unit vector
`φₙ = cⁿ Ω / √n!` is sent by `c` to a vector of norm `√(n+1)`: `‖c φₙ‖² = n + 1`. -/
theorem bose_enhancement (a c : Module.End ℂ E) (hadj : ∀ x y, ⟪c x, y⟫_ℂ = ⟪x, a y⟫_ℂ)
    (h : a * c - c * a = 1) (Ω : E) (hΩ : a Ω = 0) (hn : ‖Ω‖ = 1) (n : ℕ) :
    ‖c ((c ^ n) Ω)‖ ^ 2 = (n + 1) * ‖(c ^ n) Ω‖ ^ 2 := by
  have hc : c ((c ^ n) Ω) = (c ^ (n + 1)) Ω := by rw [pow_succ']; rfl
  rw [hc, norm_sq_pow_vacuum a c hadj h Ω hΩ, norm_sq_pow_vacuum a c hadj h Ω hΩ, hn,
    Nat.factorial_succ]
  push_cast
  ring

end Model

/-! ### §2.G: the canonical anticommutation relations -/

section CAR

variable {R : Type*} [Ring R]

/-- §2.G, Pauli exclusion. Where `2` can be cancelled, `[a*, a*]₊ = 0` says `(a*)² = 0`. -/
theorem pauli_exclusion [NoZeroSMulDivisors ℕ R] (c : R) (h : c * c + c * c = 0) : c * c = 0 := by
  have : (2 : ℕ) • (c * c) = 0 := by rw [two_nsmul]; exact h
  rcases smul_eq_zero.mp this with h2 | h2
  · norm_num at h2
  · exact h2

/-- §2.G. For one fermionic mode (`a a* + a* a = 1`, `a² = 0`) the number operator `N = a* a`
is a projection, `N² = N`: the occupation number is `0` or `1`. -/
theorem car_number_idem (a c : R) (h : a * c + c * a = 1) (ha : a * a = 0) :
    c * a * (c * a) = c * a := by
  have e : c * a * (c * a) = c * (a * c + c * a) * a - c * c * (a * a) := by noncomm_ring
  rw [e, h, ha]; simp

/-- §2.J, pull-through. For bosons `a a* = a* a + 1`, for fermions `a a* = -a* a + 1`. -/
theorem pull_through (a c : R) :
    (a * c - c * a = 1 → a * c = c * a + 1) ∧ (a * c + c * a = 1 → a * c = -(c * a) + 1) := by
  constructor <;> intro h <;> rw [← h] <;> abel

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- §2.G, boundedness (Problem 20.10). If `c` is adjoint to `a` and `[a, c]₊ = s` (the number
`‖f‖²`), then `‖a Φ‖² + ‖c Φ‖² = s ‖Φ‖²`. -/
theorem car_norm (a c : Module.End ℂ E) (hadj : ∀ x y, ⟪c x, y⟫_ℂ = ⟪x, a y⟫_ℂ) (s : ℝ)
    (h : a * c + c * a = (s : ℂ) • (1 : Module.End ℂ E)) (Φ : E) :
    ‖a Φ‖ ^ 2 + ‖c Φ‖ ^ 2 = s * ‖Φ‖ ^ 2 := by
  have h1 : ⟪c Φ, c Φ⟫_ℂ = ⟪Φ, a (c Φ)⟫_ℂ := hadj _ _
  have h2 : ⟪a Φ, a Φ⟫_ℂ = ⟪Φ, c (a Φ)⟫_ℂ := by
    rw [← inner_conj_symm Φ (c (a Φ)), hadj, inner_conj_symm]
  have h3 : a (c Φ) + c (a Φ) = (s : ℂ) • Φ := by
    have := congrArg (fun T : Module.End ℂ E => T Φ) h
    simpa using this
  have key : ⟪a Φ, a Φ⟫_ℂ + ⟪c Φ, c Φ⟫_ℂ = (s : ℂ) * ⟪Φ, Φ⟫_ℂ := by
    rw [h1, h2, add_comm, ← inner_add_right, h3, inner_smul_right]
  have hr := congrArg Complex.re key
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, inner_self_re] at hr
  exact hr

/-- §2.G, boundedness. Hence `‖a Φ‖ ≤ √s ‖Φ‖` and `‖c Φ‖ ≤ √s ‖Φ‖`: fermionic field operators
are bounded. -/
theorem car_bounded (a c : Module.End ℂ E) (hadj : ∀ x y, ⟪c x, y⟫_ℂ = ⟪x, a y⟫_ℂ) (s : ℝ)
    (h : a * c + c * a = (s : ℂ) • (1 : Module.End ℂ E)) (Φ : E) :
    ‖a Φ‖ ≤ Real.sqrt s * ‖Φ‖ ∧ ‖c Φ‖ ≤ Real.sqrt s * ‖Φ‖ := by
  have key := car_norm a c hadj s h Φ
  have hs : 0 ≤ s * ‖Φ‖ ^ 2 := by rw [← key]; positivity
  have e : Real.sqrt s * ‖Φ‖ = Real.sqrt (s * ‖Φ‖ ^ 2) := by
    by_cases h0 : ‖Φ‖ = 0
    · simp [h0]
    · have hs' : 0 ≤ s := by
        have hp : 0 < ‖Φ‖ ^ 2 := by positivity
        exact le_of_mul_le_mul_right (by simpa using hs) hp
      rw [Real.sqrt_mul hs', Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖a Φ‖, sq_nonneg ‖c Φ‖]

end CAR

/-! ### §2.D, §2.E: second quantization of one-particle operators -/

section DGamma

variable {K R ι : Type*} [CommRing K] [Ring R] [Algebra K R] [Fintype ι] [DecidableEq ι]

/-- §2.D, (20.16). `dΓ(b) = ∑ᵢⱼ bᵢⱼ aᵢ* aⱼ` for finitely many modes `aᵢ`, `cᵢ = aᵢ*`. -/
def dΓ (a c : ι → R) (b : Matrix ι ι K) : R := ∑ i, ∑ j, b i j • (c i * a j)

/-- §2.E, method. `[dΓ(b), aₗ] = -∑ⱼ bₗⱼ aⱼ` (the finite form of `[dΓ(h), a(x)] = -hₓ a(x)`),
for bosons: `[aᵢ, aⱼ*] = δᵢⱼ` and `[aᵢ, aⱼ] = 0`. -/
theorem dΓ_comm_annihilate (a c : ι → R)
    (hac : ∀ i j, a i * c j - c j * a i = if i = j then 1 else 0)
    (haa : ∀ i j, a i * a j = a j * a i) (b : Matrix ι ι K) (l : ι) :
    dΓ a c b * a l - a l * dΓ a c b = -∑ j, b l j • a j := by
  have term : ∀ i j, c i * a j * a l - a l * (c i * a j) = -(if l = i then a j else 0) := by
    intro i j
    have e : c i * a j * a l - a l * (c i * a j)
        = c i * (a j * a l - a l * a j) - (a l * c i - c i * a l) * a j := by noncomm_ring
    rw [e, haa j l, hac l i]
    split_ifs <;> simp
  unfold dΓ
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  have inner : ∀ i, (∑ j, b i j • (c i * a j)) * a l - a l * ∑ j, b i j • (c i * a j)
      = -(if l = i then ∑ j, b i j • a j else 0) := by
    intro i
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, term]
    split_ifs <;> simp
  simp only [inner]
  simp

/-- §2.D, method. `[dΓ(b), cₖ] = ∑ᵢ bᵢₖ cᵢ`: applied to a creation operator, `dΓ(b)` acts with
the matrix `b` on the orbital. -/
theorem dΓ_comm_create (a c : ι → R)
    (hac : ∀ i j, a i * c j - c j * a i = if i = j then 1 else 0)
    (hcc : ∀ i j, c i * c j = c j * c i) (b : Matrix ι ι K) (k : ι) :
    dΓ a c b * c k - c k * dΓ a c b = ∑ i, b i k • c i := by
  have term : ∀ i j, c i * a j * c k - c k * (c i * a j) = if j = k then c i else 0 := by
    intro i j
    have e : c i * a j * c k - c k * (c i * a j)
        = c i * (a j * c k - c k * a j) + (c i * c k - c k * c i) * a j := by noncomm_ring
    rw [e, hcc i k, hac j k]
    split_ifs <;> simp
  unfold dΓ
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, term]
  simp

/-- §2.D, Problem 20.7. `b ↦ dΓ(b)` is a homomorphism of Lie algebras:
`[dΓ(b₁), dΓ(b₂)] = dΓ([b₁, b₂])`, for any finite family of bosonic modes. -/
theorem dΓ_lie (a c : ι → R)
    (hac : ∀ i j, a i * c j - c j * a i = if i = j then 1 else 0)
    (haa : ∀ i j, a i * a j = a j * a i) (hcc : ∀ i j, c i * c j = c j * c i)
    (b₁ b₂ : Matrix ι ι K) :
    dΓ a c b₁ * dΓ a c b₂ - dΓ a c b₂ * dΓ a c b₁ = dΓ a c (b₁ * b₂ - b₂ * b₁) := by
  set D := dΓ a c b₁ with hD
  have step : ∀ k l, D * (c k * a l) - c k * a l * D
      = (∑ i, b₁ i k • c i) * a l - c k * ∑ j, b₁ l j • a j := by
    intro k l
    have e : D * (c k * a l) - c k * a l * D
        = (D * c k - c k * D) * a l + c k * (D * a l - a l * D) := by noncomm_ring
    rw [e, dΓ_comm_create a c hac hcc, dΓ_comm_annihilate a c hac haa]
    simp [sub_eq_add_neg]
  have lhs : D * dΓ a c b₂ - dΓ a c b₂ * D
      = ∑ k, ∑ l, b₂ k l • (D * (c k * a l) - c k * a l * D) := by
    unfold dΓ
    simp only [Finset.mul_sum, Finset.sum_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
      Finset.sum_sub_distrib]
  have rot : ∀ F : ι → ι → ι → R, ∑ k, ∑ l, ∑ i, F k l i = ∑ i, ∑ l, ∑ k, F k l i := by
    intro F
    calc ∑ k, ∑ l, ∑ i, F k l i = ∑ l, ∑ k, ∑ i, F k l i := Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ k, F k l i := Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
      _ = ∑ i, ∑ l, ∑ k, F k l i := Finset.sum_comm
  have P1 : ∑ k, ∑ l, b₂ k l • ((∑ i, b₁ i k • c i) * a l)
      = ∑ i, ∑ l, (b₁ * b₂) i l • (c i * a l) := by
    simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul]
    rw [rot]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have P2 : ∑ k, ∑ l, b₂ k l • (c k * ∑ j, b₁ l j • a j)
      = ∑ k, ∑ j, (b₂ * b₁) k j • (c k * a j) := by
    simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [lhs]
  simp only [step, smul_sub, Finset.sum_sub_distrib]
  rw [P1, P2]
  unfold dΓ
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- §2.D. The number operator is `N = dΓ(1) = ∑ᵢ aᵢ* aᵢ`. -/
theorem dΓ_one (a c : ι → R) : dΓ a c (1 : Matrix ι ι K) = ∑ i, c i * a i := by
  unfold dΓ
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply]

/-- §2.D. Every `dΓ(b)` commutes with the number operator `N = dΓ(1)`, and `dΓ(b₁)` commutes
with `dΓ(b₂)` when `b₁` commutes with `b₂` (as `H₀` with the total momentum `P`). -/
theorem dΓ_conserved (a c : ι → R)
    (hac : ∀ i j, a i * c j - c j * a i = if i = j then 1 else 0)
    (haa : ∀ i j, a i * a j = a j * a i) (hcc : ∀ i j, c i * c j = c j * c i)
    (b₁ b₂ : Matrix ι ι K) :
    dΓ a c b₁ * dΓ a c (1 : Matrix ι ι K) - dΓ a c (1 : Matrix ι ι K) * dΓ a c b₁ = 0 ∧
    (b₁ * b₂ = b₂ * b₁ → dΓ a c b₁ * dΓ a c b₂ - dΓ a c b₂ * dΓ a c b₁ = 0) := by
  have z : dΓ a c (0 : Matrix ι ι K) = 0 := by simp [dΓ]
  constructor
  · rw [dΓ_lie a c hac haa hcc]; simpa using z
  · intro h
    rw [dΓ_lie a c hac haa hcc, h, sub_self, z]

/-- §2.F, (20.28). In the eigenbasis of `h` the matrix is diagonal and
`dΓ(h) = ∑ⱼ λⱼ aⱼ* aⱼ`. -/
theorem dΓ_diagonal (a c : ι → R) (lam : ι → K) :
    dΓ a c (Matrix.diagonal lam) = ∑ j, lam j • (c j * a j) := by
  unfold dΓ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

/-- §2.F. A vector with the occupation numbers `nⱼ` (`aⱼ* aⱼ φ = nⱼ φ` for every `j`) is an
eigenvector of `dΓ(h) = ∑ⱼ λⱼ aⱼ* aⱼ` with the eigenvalue `∑ⱼ λⱼ nⱼ`. -/
theorem occupation_spectrum {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] (a c : ι → R) (lam : ι → K) (n : ι → ℕ) (φ : M)
    (hφ : ∀ j, (c j * a j) • φ = n j • φ) :
    dΓ a c (Matrix.diagonal lam) • φ = (∑ j, lam j * n j) • φ := by
  rw [dΓ_diagonal, Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_assoc, hφ j, mul_smul, Nat.cast_smul_eq_nsmul]

end DGamma

/-! ### §2.G: fermionic modes as matrices (Jordan and Wigner) -/

section JordanWigner

open Kronecker

/-- The annihilation operator of one fermionic mode in the basis (empty, occupied). -/
def f1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The parity `(-1)^N` of one mode. -/
def par : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The creation operator of the mode is the transpose. -/
theorem f1_transpose : f1ᵀ = !![0, 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- §2.G. One fermionic mode in `2 × 2` matrices: `a² = 0`, `a a* + a* a = 1`, and the number
operator `a* a` is the projection on the occupied state. -/
theorem car_one_mode :
    f1 * f1 = 0 ∧ f1 * f1ᵀ + f1ᵀ * f1 = 1 ∧ f1ᵀ * f1 = !![0, 0; 0, 1] ∧
    (f1ᵀ * f1) * (f1ᵀ * f1) = f1ᵀ * f1 := by
  rw [f1_transpose]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [f1, Matrix.mul_apply, Fin.sum_univ_two]

/-- The parity anticommutes with `a` and with `a*`, and squares to one. -/
theorem par_anticomm : f1 * par + par * f1 = 0 ∧ f1ᵀ * par + par * f1ᵀ = 0 ∧ par * par = 1 := by
  rw [f1_transpose]
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [f1, par, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two fermionic modes on `ℝ² ⊗ ℝ²` (Jordan–Wigner): `a₁ = a ⊗ 1`, `a₂ = (-1)^N ⊗ a`. -/
def jw1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := f1 ⊗ₖ 1

/-- The second mode carries the parity of the first. -/
def jw2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := par ⊗ₖ f1

/-- §2.G. The two modes satisfy the anticommutation relations among annihilators,
`[aᵢ, aⱼ]₊ = 0`, in particular `a₁² = a₂² = 0`. -/
theorem jw_annihilators :
    jw1 * jw1 = 0 ∧ jw2 * jw2 = 0 ∧ jw1 * jw2 + jw2 * jw1 = 0 := by
  obtain ⟨h1, -, -, -⟩ := car_one_mode
  obtain ⟨h2, -, -⟩ := par_anticomm
  refine ⟨?_, ?_, ?_⟩
  · simp only [jw1, ← Matrix.mul_kronecker_mul, h1, Matrix.zero_kronecker]
  · simp only [jw2, ← Matrix.mul_kronecker_mul, h1, Matrix.kronecker_zero]
  · simp only [jw1, jw2, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.add_kronecker, h2, Matrix.zero_kronecker]

/-- §2.G. The anticommutation relations `[aᵢ, aⱼ*]₊ = δᵢⱼ` for the two modes. -/
theorem jw_car :
    jw1 * jw1ᵀ + jw1ᵀ * jw1 = 1 ∧ jw2 * jw2ᵀ + jw2ᵀ * jw2 = 1 ∧
    jw1 * jw2ᵀ + jw2ᵀ * jw1 = 0 ∧ jw2 * jw1ᵀ + jw1ᵀ * jw2 = 0 := by
  obtain ⟨-, h1, -, -⟩ := car_one_mode
  obtain ⟨h2, h3, h4⟩ := par_anticomm
  have pt : parᵀ = par := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [par, Matrix.transpose_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [jw1, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.add_kronecker, h1,
      Matrix.one_kronecker_one]
  · simp only [jw2, ← Matrix.kroneckerMap_transpose, pt, ← Matrix.mul_kronecker_mul, h4,
      ← Matrix.kronecker_add, h1, Matrix.one_kronecker_one]
  · simp only [jw1, jw2, ← Matrix.kroneckerMap_transpose, pt, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.add_kronecker, h2, Matrix.zero_kronecker]
  · have h2' : par * f1ᵀ + f1ᵀ * par = 0 := by rw [add_comm]; exact h3
    simp only [jw1, jw2, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.add_kronecker, h2',
      Matrix.zero_kronecker]

/-- §2.G. The state with both modes occupied changes sign when the two creators are exchanged:
`a₁* a₂* = -a₂* a₁*` (the sign of a Slater determinant under the exchange of two orbitals). -/
theorem jw_creators : jw1ᵀ * jw2ᵀ = -(jw2ᵀ * jw1ᵀ) := by
  obtain ⟨-, -, h⟩ := jw_annihilators
  have := congrArg Matrix.transpose h
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero] at this
  exact eq_neg_of_add_eq_zero_right this

end JordanWigner

/-! ### §2.F, §2.H: the oscillator, the rescaled fields and Wick's formula -/

section Rescale

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

/-- §2.F. With `a = αx + βp` and `a* = αx - βp` one has `[a, a*] = -2αβ [x, p]`. -/
theorem ladder_from_xp (x p : R) (α β : K) :
    (α • x + β • p) * (α • x - β • p) - (α • x - β • p) * (α • x + β • p)
      = (-2 * α * β) • (x * p - p * x) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_sub]
  module

/-- §2.H. The rescaled fields `ψ = s a`, `ψ* = s a*` with `s² = g` satisfy `[ψ, ψ*] = g`:
the coupling constant stands where Planck's constant stands in `[x, p] = iħ`. -/
theorem rescaled_ccr (a c : R) (h : a * c - c * a = 1) (s g : K) (hs : s ^ 2 = g) :
    (s • a) * (s • c) - (s • c) * (s • a) = g • (1 : R) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, h, ← pow_two, hs]

/-- §2.H. The rescaled monomials: `ψ* ψ = g a* a` and `ψ* ψ* ψ ψ = g² a* a* a a`. Hence with
the interaction `g v` both terms of `H`, `a* h a` and `(g/2) a* a* v a a`, are `1/g` times the
terms of `Ĥ`: `H = Ĥ/g`. -/
theorem rescaled_hamiltonian (a c : R) (s g : K) (hs : s ^ 2 = g) :
    (s • c) * (s • a) = g • (c * a) ∧
    (s • c) * (s • c) * ((s • a) * (s • a)) = (g ^ 2) • (c * c * (a * a)) := by
  constructor
  · rw [smul_mul_smul_comm, ← pow_two, hs]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, ← hs]
    congr 1; ring

/-- §2.H, Wick's commutator formula for one mode with `[ψ, ψ*] = g`, on `A = ψ²` and `B = ψ̄²`:
`[ψ², ψ*²] = 4g ψ*ψ + 2g²`. The term with `g` is the Poisson bracket, the term with `g²` is the
double contraction, and the series stops there. -/
theorem wick_two (p q : R) (g : K) (h : p * q = q * p + g • 1) :
    p * p * (q * q) - q * q * (p * p) = (4 * g) • (q * p) + (2 * g ^ 2) • (1 : R) := by
  have e1 : p * p * (q * q) = p * (p * q) * q := by noncomm_ring
  have e2 : p * (q * p) * q = (p * q) * (p * q) := by noncomm_ring
  have e3 : q * (p * q) * p = q * q * (p * p) + g • (q * p) := by
    rw [h]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  rw [e1, h, mul_add, add_mul, e2, h]
  simp only [h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_add,
    smul_smul]
  have e4 : q * p * (q * p) = q * (p * q) * p := by noncomm_ring
  rw [e4, e3]
  module

end Rescale

/-- §2.F. From `[x, p] = iħ`: the operators `a = (mωx + ip)/s`, `a* = (mωx - ip)/s` with
`s² = 2mħω` satisfy `[a, a*] = 1`. -/
theorem oscillator_ccr {R : Type*} [Ring R] [Algebra ℂ R] (x p : R) (m ω ħ s : ℝ)
    (hs : s ^ 2 = 2 * m * ħ * ω) (hs0 : s ≠ 0) (h : x * p - p * x = (I * ħ : ℂ) • (1 : R)) :
    (((m * ω / s : ℝ) : ℂ) • x + (I / s : ℂ) • p) * (((m * ω / s : ℝ) : ℂ) • x - (I / s : ℂ) • p)
      - (((m * ω / s : ℝ) : ℂ) • x - (I / s : ℂ) • p) * (((m * ω / s : ℝ) : ℂ) • x + (I / s : ℂ) • p)
      = 1 := by
  rw [ladder_from_xp, h, smul_smul]
  have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hs' : (s : ℂ) ^ 2 = 2 * m * ħ * ω := by exact_mod_cast hs
  have : -2 * ((m * ω / s : ℝ) : ℂ) * (I / s) * (I * ħ) = 1 := by
    push_cast
    field_simp
    rw [hs']
    linear_combination (-2 * (m : ℂ) * ω * ħ) * I_sq
  rw [this, one_smul]

/-! ### §1.D, §2.G: Slater determinants and the counting of states -/

section Slater

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- §1.D, §2.G. The Slater determinant `det[fᵢ(xⱼ)]` of orbitals `f` at the points `x`. -/
def slater (f : ι → X → ℂ) (x : ι → X) : ℂ := (Matrix.of fun i j => f i (x j)).det

/-- §2.G. The determinant written out: `det[fᵢ(xⱼ)] = ∑_π sign(π) ∏ᵢ fᵢ(x_{π(i)})`, which is
`n!` times the antisymmetrized product. -/
theorem slater_expansion (f : ι → X → ℂ) (x : ι → X) :
    slater f x = ∑ π : Equiv.Perm ι, (Equiv.Perm.sign π : ℂ) * ∏ i, f i (x (π i)) := by
  unfold slater
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp [Matrix.transpose_apply, Units.smul_def]

/-- §2.G, Pauli exclusion. A Slater determinant with two equal orbitals vanishes. -/
theorem slater_same_orbital (f : ι → X → ℂ) (x : ι → X) (i j : ι) (hij : i ≠ j)
    (h : f i = f j) : slater f x = 0 := by
  unfold slater
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [h]

/-- §2.G. It also vanishes when two particles sit at the same point. -/
theorem slater_same_point (f : ι → X → ℂ) (x : ι → X) (i j : ι) (hij : i ≠ j)
    (h : x i = x j) : slater f x = 0 := by
  unfold slater
  apply Matrix.det_zero_of_column_eq hij
  intro k
  simp [h]

/-- §2.G. Antisymmetry: permuting the particles by `σ` multiplies the Slater determinant by the
sign of `σ`. -/
theorem slater_antisymmetric (f : ι → X → ℂ) (x : ι → X) (σ : Equiv.Perm ι) :
    slater f (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * slater f x := by
  unfold slater
  have : (Matrix.of fun i j => f i ((x ∘ σ) j))
      = (Matrix.of fun i j => f i (x j)).submatrix id σ := by
    ext i j; simp
  rw [this, Matrix.det_permute']

/-- §1.E, item 4. Mixing the orbitals by a matrix `U` multiplies the Slater determinant by
`det U`: for a unitary `U` the state changes by a phase only. -/
theorem slater_mixing (f : ι → X → ℂ) (U : Matrix ι ι ℂ) (x : ι → X) :
    slater (fun j y => ∑ k, U j k * f k y) x = U.det * slater f x := by
  unfold slater
  rw [← Matrix.det_mul]
  congr 1

/-- §2.G, check for `n = 2`: the determinant is `f₁(x₁) f₂(x₂) - f₁(x₂) f₂(x₁)`. -/
theorem slater_two (f : Fin 2 → X → ℂ) (x : Fin 2 → X) :
    slater f x = f 0 (x 0) * f 1 (x 1) - f 0 (x 1) * f 1 (x 0) := by
  unfold slater
  rw [Matrix.det_fin_two]
  simp

/-- §2.G. In Mathlib's exterior algebra (the fermionic Fock space before completion) creators
anticommute and square to zero; both statements are Mathlib's. -/
theorem exterior_car {M : Type*} [AddCommGroup M] [Module ℂ M] (f g : M) :
    ExteriorAlgebra.ι ℂ f * ExteriorAlgebra.ι ℂ g + ExteriorAlgebra.ι ℂ g * ExteriorAlgebra.ι ℂ f
      = 0 ∧ ExteriorAlgebra.ι ℂ f * ExteriorAlgebra.ι ℂ f = 0 :=
  ⟨ExteriorAlgebra.ι_add_mul_swap f g, ExteriorAlgebra.ι_sq_zero f⟩

/-- §2.G. With `d` orbitals, the states of `n` fermions are the sets of `n` occupied orbitals:
there are `d` over `n` of them (Mathlib's count of subsets). -/
theorem fermion_count (d n : ℕ) :
    (Finset.powersetCard n (Finset.univ : Finset (Fin d))).card = d.choose n := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- §2.G. The fermionic Fock space over `d` orbitals has dimension `2^d`: every orbital is
empty or occupied, and the sectors add up, `∑ₙ C(d, n) = 2^d`. -/
theorem fermion_fock_count (d : ℕ) :
    Fintype.card (Finset (Fin d)) = 2 ^ d ∧ ∑ n ∈ Finset.range (d + 1), d.choose n = 2 ^ d := by
  refine ⟨by simp, Nat.sum_range_choose d⟩

/-- §2.F. With `d` orbitals, the states of `n` bosons are the multisets of `n` orbitals
(occupation numbers with sum `n`): there are `C(d + n - 1, n)` of them (Mathlib's count). -/
theorem boson_count (d n : ℕ) : Fintype.card (Sym (Fin d) n) = (d + n - 1).choose n := by
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]

end Slater

/-! ### §1.D, §1.E, §1.G: finite models of the mean-field formulas -/

section FiniteModel

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- §1.H, factorization. On a finite set of sites, the sum of `∏ⱼ ρ(xⱼ)` over all
configurations of `n` particles is `(∑ₓ ρ(x))ⁿ` (Mathlib's `Fintype.sum_pow`). -/
theorem product_factorizes (ρ : X → ℝ) (n : ℕ) :
    ∑ x : Fin n → X, ∏ j, ρ (x j) = (∑ y, ρ y) ^ n :=
  (Fintype.sum_pow ρ n).symm

/-- §1.D, counting. There are `n(n-1)` ordered pairs of distinct particles. -/
theorem ordered_pairs (n : ℕ) :
    (Finset.univ.offDiag : Finset (Fin n × Fin n)).card = n * (n - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- §1.D, §1.E, counting. The pair energy per particle carries `(n-1)/2`, and for orbitals
normalized to `n` the product state has the coefficient `1/2 - 1/(2n)` instead of `1/2`. -/
theorem pair_coefficient (n : ℝ) (hn : n ≠ 0) :
    (1 / n) * (1 / 2) * (n * (n - 1)) = (n - 1) / 2 ∧
    (1 / 2) * (n * (n - 1)) / n ^ 2 = 1 / 2 - 1 / (2 * n) := by
  constructor <;> field_simp

/-- §1.D, Prop. 14.3 for two particles on a finite set of sites. For the product state
`Ψ(x, y) = ψ(x) ψ(y)` and `H₂ = h ⊗ 1 + 1 ⊗ h + v(x, y)`:
`⟨Ψ, H₂Ψ⟩ = 2 ⟨ψ, hψ⟩ ‖ψ‖² + ∑ |ψ(x)|² v(x, y) |ψ(y)|²`. -/
theorem hartree_energy_two (h v : Matrix X X ℂ) (ψ : X → ℂ) :
    ∑ x, ∑ y, conj (ψ x * ψ y) * ((h *ᵥ ψ) x * ψ y + ψ x * (h *ᵥ ψ) y + v x y * (ψ x * ψ y))
      = 2 * (star ψ ⬝ᵥ h *ᵥ ψ) * (star ψ ⬝ᵥ ψ)
        + ∑ x, ∑ y, (conj (ψ x) * ψ x) * v x y * (conj (ψ y) * ψ y) := by
  have e : ∀ x y, conj (ψ x * ψ y) * ((h *ᵥ ψ) x * ψ y + ψ x * (h *ᵥ ψ) y + v x y * (ψ x * ψ y))
      = (conj (ψ x) * (h *ᵥ ψ) x) * (conj (ψ y) * ψ y)
        + (conj (ψ x) * ψ x) * (conj (ψ y) * (h *ᵥ ψ) y)
        + (conj (ψ x) * ψ x) * v x y * (conj (ψ y) * ψ y) := by
    intro x y; rw [map_mul]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  ring

/-- §1.E, the check of (14.13). With `γ(x, y) = ∑ᵢ ψᵢ(x) conj ψᵢ(y)`, the exchange operator with
the kernel `v(x, y) γ(x, y)` applied to `φ` is `∑ᵢ (v * (conj ψᵢ φ)) ψᵢ`. -/
theorem exchange_term (v : Matrix X X ℂ) (ψ : ι → X → ℂ) (φ : X → ℂ) (x : X) :
    ∑ y, (v x y * ∑ i, ψ i x * conj (ψ i y)) * φ y
      = ∑ i, (∑ y, v x y * (conj (ψ i y) * φ y)) * ψ i x := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  ring

variable [DecidableEq ι]

/-- §1.E. For orthonormal orbitals `γ = ∑ᵢ |ψᵢ⟩⟨ψᵢ|` is a projection, `γ² = γ`, and it is
Hermitian. -/
theorem gamma_projection (ψ : ι → X → ℂ)
    (hon : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) :
    (∑ i, vecMulVec (ψ i) (star (ψ i))) * (∑ i, vecMulVec (ψ i) (star (ψ i)))
      = ∑ i, vecMulVec (ψ i) (star (ψ i)) ∧
    (∑ i, vecMulVec (ψ i) (star (ψ i)))ᴴ = ∑ i, vecMulVec (ψ i) (star (ψ i)) := by
  constructor
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    simp only [Matrix.vecMulVec_mul_vecMulVec, hon]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y
    simp [vecMulVec_apply, mul_comm]

omit [Fintype X] in
/-- §1.E, item 4. A unitary mixing of the orbitals, `ψⱼ ↦ ∑ₖ Uⱼₖ ψₖ`, does not change
`γ(x, y) = ∑ᵢ ψᵢ(x) conj ψᵢ(y)`: only the span of the orbitals is physical. -/
theorem gamma_mixing (ψ : ι → X → ℂ) (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (x y : X) :
    ∑ j, (∑ k, U j k * ψ k x) * conj (∑ l, U j l * ψ l y) = ∑ k, ψ k x * conj (ψ k y) := by
  have hkl : ∀ k l, ∑ j, conj (U j l) * U j k = if l = k then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hU l) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have rot : ∀ F : ι → ι → ι → ℂ, ∑ j, ∑ l, ∑ k, F j l k = ∑ k, ∑ l, ∑ j, F j l k := by
    intro F
    calc ∑ j, ∑ l, ∑ k, F j l k = ∑ l, ∑ j, ∑ k, F j l k := Finset.sum_comm
      _ = ∑ l, ∑ k, ∑ j, F j l k := Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
      _ = ∑ k, ∑ l, ∑ j, F j l k := Finset.sum_comm
  rw [rot]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ l, ∑ j, U j k * ψ k x * (conj (U j l) * conj (ψ l y))
      = (∑ j, conj (U j l) * U j k) * (ψ k x * conj (ψ l y)) := by
    intro l
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [this, hkl]
  simp

/-- §1.G, worked example. Two bosons in the product state `φ ⊗ φ` (coefficients
`C(x, y) = φ(x) φ(y)`, `‖φ‖ = 1`): the one-particle density matrix `C C*` is the projection on
`φ`. -/
theorem density_product (φ : X → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    (vecMulVec φ φ) * (vecMulVec φ φ)ᴴ = vecMulVec φ (star φ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply]
  have : ∀ z, φ x * φ z * star (φ y * φ z) = φ x * star (φ y) * (star (φ z) * φ z) := by
    intro z; rw [star_mul']; ring
  simp only [this, ← Finset.mul_sum]
  have h1 : ∑ z, star (φ z) * φ z = 1 := by simpa [dotProduct] using hφ
  rw [h1, mul_one]

/-- §1.G, worked example. Two bosons in `(φ ⊗ χ + χ ⊗ φ)/√2` with `φ ⊥ χ` orthonormal: the
one-particle density matrix is `½ P_φ + ½ P_χ` (stated without the root: for the coefficients
`C = φ ⊗ χ + χ ⊗ φ` of norm `√2`, `C C* = P_φ + P_χ`). There is no condensation. -/
theorem density_symmetric (φ χ : X → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (hχ : star χ ⬝ᵥ χ = 1)
    (hφχ : star φ ⬝ᵥ χ = 0) :
    (1 / 2 : ℂ) • ((vecMulVec φ χ + vecMulVec χ φ) * (vecMulVec φ χ + vecMulVec χ φ)ᴴ)
      = (1 / 2 : ℂ) • vecMulVec φ (star φ) + (1 / 2 : ℂ) • vecMulVec χ (star χ) := by
  have h1 : ∑ z, star (φ z) * φ z = 1 := by simpa [dotProduct] using hφ
  have h2 : ∑ z, star (χ z) * χ z = 1 := by simpa [dotProduct] using hχ
  have h3 : ∑ z, star (φ z) * χ z = 0 := by simpa [dotProduct] using hφχ
  have h4 : ∑ z, star (χ z) * φ z = 0 := by
    have := congrArg star h3
    simpa [mul_comm] using this
  rw [← smul_add]
  congr 1
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, vecMulVec_apply,
    Pi.star_apply]
  have : ∀ z, (φ x * χ z + χ x * φ z) * star (φ y * χ z + χ y * φ z)
      = φ x * star (φ y) * (star (χ z) * χ z) + φ x * star (χ y) * (star (φ z) * χ z)
        + χ x * star (φ y) * (star (χ z) * φ z) + χ x * star (χ y) * (star (φ z) * φ z) := by
    intro z; rw [star_add, star_mul', star_mul']; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3, h4]
  ring

/-- §1.G. The trace of that density matrix is one and its square has trace `½`: the largest
eigenvalue is `λ₁ = ½`, not `1`. -/
theorem density_symmetric_trace (φ χ : X → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (hχ : star χ ⬝ᵥ χ = 1)
    (hφχ : star φ ⬝ᵥ χ = 0) :
    ((1 / 2 : ℂ) • vecMulVec φ (star φ) + (1 / 2 : ℂ) • vecMulVec χ (star χ)).trace = 1 ∧
    (((1 / 2 : ℂ) • vecMulVec φ (star φ) + (1 / 2 : ℂ) • vecMulVec χ (star χ))
      * ((1 / 2 : ℂ) • vecMulVec φ (star φ) + (1 / 2 : ℂ) • vecMulVec χ (star χ))).trace
      = 1 / 2 := by
  have hχφ : star χ ⬝ᵥ φ = 0 := by
    have := congrArg star hφχ
    simpa [dotProduct, mul_comm] using this
  have hφ' : φ ⬝ᵥ star φ = 1 := by rw [dotProduct_comm]; exact hφ
  have hχ' : χ ⬝ᵥ star χ = 1 := by rw [dotProduct_comm]; exact hχ
  have t : ∀ a b : X → ℂ, (vecMulVec a (star b)).trace = star b ⬝ᵥ a := by
    intro a b
    simp [Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  constructor
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t, t, hφ, hχ]
    norm_num
  · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
      hφ, hχ, hφχ, hχφ, Matrix.trace_add, Matrix.trace_smul]
    simp [hφ', hχ']
    norm_num

end FiniteModel

/-! ### §1.E, §1.F, §1.H: the discrete Gross–Pitaevskii equation and its conservation laws -/

/-- The inclusion of `ℝ` in `ℂ` has the derivative `1`. -/
theorem hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

section Dynamics

variable {X : Type*} [Fintype X]

/-- The right-hand side of the Gross–Pitaevskii equation on a finite set of sites,
`∂E/∂ψ̄ = Hψ + g |ψ|² ψ`. -/
def field (H : Matrix X X ℂ) (g : ℝ) (ψ : X → ℂ) : X → ℂ :=
  fun x => (H *ᵥ ψ) x + g * (conj (ψ x) * ψ x) * ψ x

/-- The particle number `N(ψ) = ∑ |ψ(x)|²`. -/
def number (ψ : X → ℂ) : ℂ := ∑ x, conj (ψ x) * ψ x

/-- The energy `E(ψ) = ⟨ψ, Hψ⟩ + (g/2) ∑ |ψ(x)|⁴`. -/
noncomputable def energy (H : Matrix X X ℂ) (g : ℝ) (ψ : X → ℂ) : ℂ :=
  ∑ x, conj (ψ x) * (H *ᵥ ψ) x + (g / 2) * ∑ x, (conj (ψ x) * ψ x) ^ 2

/-- A Hermitian matrix moves from one side of the scalar product to the other. -/
theorem herm_sum (H : Matrix X X ℂ) (hH : H.IsHermitian) (φ ψ : X → ℂ) :
    ∑ x, conj (φ x) * (H *ᵥ ψ) x = ∑ x, conj ((H *ᵥ φ) x) * ψ x := by
  have h : star φ ⬝ᵥ H *ᵥ ψ = star (H *ᵥ φ) ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
  simpa [dotProduct] using h

/-- §1.D, proof of Prop. 14.1. For the number `z = ⟨Ψ, ∂ₜΨ⟩`: `-ħ Im z = Re(iħ z)` and
`Im(iħ z) = ħ Re z`. -/
theorem action_density (ħ : ℝ) (z : ℂ) :
    -ħ * z.im = (I * ħ * z).re ∧ (I * ħ * z).im = ħ * z.re := by
  constructor <;> simp [Complex.mul_re, Complex.mul_im]

/-- §1.D, proof of Prop. 14.1. `d/dt ‖Ψ‖² = 2 Re⟨Ψ, ∂ₜΨ⟩`, on a finite set of sites. -/
theorem number_derivative (ψ : ℝ → X → ℂ) (ψ' : X → ℂ) (t : ℝ)
    (hd : ∀ x, HasDerivAt (fun s => ψ s x) (ψ' x) t) :
    HasDerivAt (fun s => number (ψ s)) ((2 * (∑ x, conj (ψ t x) * ψ' x).re : ℝ) : ℂ) t := by
  have hc : ∀ x, HasDerivAt (fun s => conj (ψ s x)) (conj (ψ' x)) t := fun x => (hd x).star
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hc x).mul (hd x)
  unfold number
  convert h using 1
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.re_sum, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  · simp only [Complex.ofReal_im, Complex.im_sum, Complex.add_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    symm
    apply Finset.sum_eq_zero
    intro x _
    ring

/-- §1.E, §1.H. Conservation of the particle number: along a solution of
`i ψ' = Hψ + g |ψ|² ψ` with a Hermitian `H` and a real `g`, on a finite set of sites,
`d/dt N(ψ) = 0`. -/
theorem number_conserved (H : Matrix X X ℂ) (hH : H.IsHermitian) (g : ℝ) (ψ : ℝ → X → ℂ)
    (ψ' : X → ℂ) (t : ℝ) (hd : ∀ x, HasDerivAt (fun s => ψ s x) (ψ' x) t)
    (heq : ∀ x, I * ψ' x = field H g (ψ t) x) :
    HasDerivAt (fun s => number (ψ s)) 0 t := by
  have h := number_derivative ψ ψ' t hd
  have hψ' : ∀ x, ψ' x = -I * field H g (ψ t) x := by
    intro x; rw [← heq x, ← mul_assoc]; simp
  have hS : conj (∑ x, conj (ψ t x) * field H g (ψ t) x) = ∑ x, conj (ψ t x) * field H g (ψ t) x := by
    have e : ∀ x, conj (ψ t x) * field H g (ψ t) x
        = conj (ψ t x) * (H *ᵥ ψ t) x + g * (conj (ψ t x) * ψ t x) ^ 2 := by
      intro x; unfold field; ring
    simp only [e, Finset.sum_add_distrib, map_add, map_sum, map_mul, map_pow, Complex.conj_conj,
      Complex.conj_ofReal]
    congr 1
    · rw [herm_sum H hH]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      ring
  have hre : (∑ x, conj (ψ t x) * ψ' x).re = 0 := by
    have e : ∑ x, conj (ψ t x) * ψ' x = -I * ∑ x, conj (ψ t x) * field H g (ψ t) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hψ' x]; ring
    have him : (∑ x, conj (ψ t x) * field H g (ψ t) x).im = 0 := by
      have := congrArg Complex.im hS
      rw [Complex.conj_im] at this
      linarith
    rw [e]
    simp [Complex.mul_re, him]
  rw [hre] at h
  simpa using h

/-- §1.E, §1.H. Conservation of the energy along the same equation: `d/dt E(ψ) = 0`, because
`d/dt E = 2 Re⟨∂E/∂ψ̄, ψ'⟩` and `ψ' = -i ∂E/∂ψ̄`. -/
theorem energy_conserved (H : Matrix X X ℂ) (hH : H.IsHermitian) (g : ℝ) (ψ : ℝ → X → ℂ)
    (ψ' : X → ℂ) (t : ℝ) (hd : ∀ x, HasDerivAt (fun s => ψ s x) (ψ' x) t)
    (heq : ∀ x, I * ψ' x = field H g (ψ t) x) :
    HasDerivAt (fun s => energy H g (ψ s)) 0 t := by
  have hc : ∀ x, HasDerivAt (fun s => conj (ψ s x)) (conj (ψ' x)) t := fun x => (hd x).star
  have hHd : ∀ x, HasDerivAt (fun s => (H *ᵥ ψ s) x) ((H *ᵥ ψ') x) t := by
    intro x
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun y _ => (hd y).const_mul (H x y)
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hc x).mul (hHd x)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ((hc x).mul (hd x)).fun_pow 2
  have h := h1.add (h2.const_mul ((g : ℂ) / 2))
  unfold energy
  convert h using 1
  have hψ' : ∀ x, ψ' x = -I * field H g (ψ t) x := by
    intro x; rw [← heq x, ← mul_assoc]; simp
  have hsplit : ∑ x, (conj (ψ' x) * (H *ᵥ ψ t) x + conj (ψ t x) * (H *ᵥ ψ') x)
      = ∑ x, (conj (ψ' x) * (H *ᵥ ψ t) x + conj ((H *ᵥ ψ t) x) * ψ' x) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, herm_sum H hH (ψ t) ψ']
  rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
  symm
  apply Finset.sum_eq_zero
  intro x _
  rw [hψ' x]
  unfold field
  simp only [Pi.mul_apply, map_mul, map_neg, map_add, Complex.conj_I, Complex.conj_conj,
    Complex.conj_ofReal, show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

/-- §1.F. A stationary state: if `Hφ + g |φ|² φ = λφ` (the nonlinear eigenvalue problem
(14.14) with `λ = -ħμ`), then `ψ(t) = e^{-iλt} φ` solves `i ψ' = Hψ + g |ψ|² ψ`. -/
theorem stationary_solves (H : Matrix X X ℂ) (g lam : ℝ) (φ : X → ℂ)
    (hφ : ∀ x, field H g φ x = lam * φ x) (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ => cexp (-I * lam * s) * φ x) (-I * lam * cexp (-I * lam * t) * φ x) t ∧
    I * (-I * lam * cexp (-I * lam * t) * φ x)
      = field H g (fun y => cexp (-I * lam * t) * φ y) x := by
  constructor
  · have h0 : HasDerivAt (fun s : ℝ => -I * lam * (s : ℂ)) (-I * lam) t := by
      simpa using (hasDerivAt_ofReal t).const_mul (-I * (lam : ℂ))
    have := (h0.cexp).mul_const (φ x)
    convert this using 1
    ring
  · have hu : conj (cexp (-I * lam * t)) * cexp (-I * lam * t) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp
    have hm : (H *ᵥ fun y => cexp (-I * lam * t) * φ y) x = cexp (-I * lam * t) * (H *ᵥ φ) x := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    have hφx := hφ x
    unfold field at hφx ⊢
    simp only [hm, map_mul]
    have : (g : ℂ) * (conj (cexp (-I * lam * t)) * conj (φ x) * (cexp (-I * lam * t) * φ x))
          * (cexp (-I * lam * t) * φ x)
        = cexp (-I * lam * t) * (conj (cexp (-I * lam * t)) * cexp (-I * lam * t))
          * (g * (conj (φ x) * φ x) * φ x) := by ring
    rw [this, hu]
    linear_combination (-(lam : ℂ) * cexp (-I * lam * t) * φ x) * I_sq
      - cexp (-I * lam * t) * hφx

/-- §1.F. The uniform state: if every row of `H` has the sum `e`, the constant function `c`
solves the stationary equation with the nonlinear eigenvalue `λ = e + g |c|²` (kinetic part plus
coupling times density). -/
theorem uniform_state (H : Matrix X X ℂ) (g : ℝ) (e c : ℂ) (he : ∀ x, ∑ y, H x y = e) (x : X) :
    field H g (fun _ => c) x = (e + g * (conj c * c)) * c := by
  unfold field
  have : (H *ᵥ fun _ => c) x = e * c := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, he]
  rw [this]; ring

end Dynamics

/-- §1.F. The multiplier is the derivative of the energy in the particle number: the uniform
state with `n` particles on `V` sites has the energy `e n + g n²/(2V)`, and its derivative in `n`
is the nonlinear eigenvalue `e + g n/V` of `uniform_state`. -/
theorem multiplier_is_derivative (e g V n : ℝ) :
    HasDerivAt (fun s : ℝ => e * s + g * s ^ 2 / (2 * V)) (e + g * (n / V)) n := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * n) n := by simpa using hasDerivAt_pow 2 n
  have h := ((hasDerivAt_id' n).const_mul e).add ((h1.const_mul g).div_const (2 * V))
  convert h using 1
  by_cases hV : V = 0
  · simp [hV]
  · field_simp

/-- §1.D, §1.E. Wirtinger's derivative of the energy density of one mode,
`E = e |ψ|² + (g/2) |ψ|⁴` with `ψ = x + iy`: `½(∂ₓ + i∂_y) E = (e + g |ψ|²) ψ`. With `e = 0`,
`g = 2` this is `∂|ψ|⁴/∂ψ̄ = 2 |ψ|² ψ`. -/
theorem wirtinger_energy (e g x y : ℝ) :
    HasDerivAt (fun s : ℝ => e * (s ^ 2 + y ^ 2) + g / 2 * (s ^ 2 + y ^ 2) ^ 2)
      (2 * e * x + 2 * g * x * (x ^ 2 + y ^ 2)) x ∧
    HasDerivAt (fun s : ℝ => e * (x ^ 2 + s ^ 2) + g / 2 * (x ^ 2 + s ^ 2) ^ 2)
      (2 * e * y + 2 * g * y * (x ^ 2 + y ^ 2)) y ∧
    (1 / 2 : ℂ) * ((2 * e * x + 2 * g * x * (x ^ 2 + y ^ 2) : ℝ)
        + I * (2 * e * y + 2 * g * y * (x ^ 2 + y ^ 2) : ℝ))
      = (e + g * (x ^ 2 + y ^ 2)) * (x + y * I) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const (y ^ 2)
    have h := (h1.const_mul e).add ((h1.pow 2).const_mul (g / 2))
    convert h using 1
    ring
  · have h1 : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_add (x ^ 2)
    have h := (h1.const_mul e).add ((h1.pow 2).const_mul (g / 2))
    convert h using 1
    ring
  · push_cast; ring

/-- §1.H, the blow-up alternative. A quantity bounded above by a parabola that opens downwards
cannot stay positive: if `c < 0`, then `I₀ + I₁ T + c T² < 0` for some `T > 0`. -/
theorem virial_blowup (I0 I1 c : ℝ) (hc : c < 0) : ∃ T : ℝ, 0 < T ∧ I0 + I1 * T + c * T ^ 2 < 0 := by
  set T := 1 + (|I0| + |I1| + 1) / (-c) with hT
  have hpos : 0 < (|I0| + |I1| + 1) / (-c) := by
    apply div_pos _ (by linarith)
    positivity
  have hT1 : 1 ≤ T := by linarith
  have hcT : -c * T ≥ |I0| + |I1| + 1 := by
    have hc0 : c ≠ 0 := ne_of_lt hc
    have : -c * ((|I0| + |I1| + 1) / (-c)) = |I0| + |I1| + 1 := by
      field_simp
    have h0 : 0 < -c := by linarith
    nlinarith
  refine ⟨T, by linarith, ?_⟩
  have h0 : I0 ≤ |I0| := le_abs_self _
  have h1 : I1 ≤ |I1| := le_abs_self _
  have a0 : 0 ≤ |I0| := abs_nonneg _
  have a1 : 0 ≤ |I1| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ T),
    mul_le_mul_of_nonneg_right hcT (by linarith : (0 : ℝ) ≤ T),
    mul_le_mul_of_nonneg_left hT1 a0]

/-- §1.E, the Galilean boost. The phase `e^{i(mux - ½mu²t)/ħ}` of the boost has the derivatives
`∂ₜ = -(i mu²/2ħ)·` and `∂ₓ = (i mu/ħ)·`, and these satisfy the free Schrödinger equation
`iħ ∂ₜ = -(ħ²/2m) ∂ₓ²`: `iħ · (-(i mu²/2ħ)) = -(ħ²/2m)(i mu/ħ)²`. -/
theorem boost_phase (m u ħ x t : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    HasDerivAt (fun s : ℝ => cexp (I * (m * u * x - m * u ^ 2 * s / 2) / ħ))
      (-(I * m * u ^ 2 / (2 * ħ)) * cexp (I * (m * u * x - m * u ^ 2 * t / 2) / ħ)) t ∧
    HasDerivAt (fun s : ℝ => cexp (I * (m * u * s - m * u ^ 2 * t / 2) / ħ))
      (I * m * u / ħ * cexp (I * (m * u * x - m * u ^ 2 * t / 2) / ħ)) x ∧
    I * ħ * (-(I * m * u ^ 2 / (2 * ħ))) = -((ħ : ℂ) ^ 2 / (2 * m)) * (I * m * u / ħ) ^ 2 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  refine ⟨?_, ?_, ?_⟩
  · have h0 : HasDerivAt (fun s : ℝ => I * (m * u * x - m * u ^ 2 * (s : ℂ) / 2) / ħ)
        (-(I * m * u ^ 2 / (2 * ħ))) t := by
      have := ((((hasDerivAt_ofReal t).const_mul ((m : ℂ) * u ^ 2)).div_const
        2).const_sub ((m : ℂ) * u * x)).const_mul I |>.div_const (ħ : ℂ)
      convert this using 1
      simp
      field_simp
    have := h0.cexp
    convert this using 1
    ring
  · have h0 : HasDerivAt (fun s : ℝ => I * (m * u * (s : ℂ) - m * u ^ 2 * t / 2) / ħ)
        (I * m * u / ħ) x := by
      have := ((((hasDerivAt_ofReal x).const_mul ((m : ℂ) * u)).sub_const
        ((m : ℂ) * u ^ 2 * t / 2)).const_mul I).div_const (ħ : ℂ)
      convert this using 1
      simp [mul_assoc]
    have := h0.cexp
    convert this using 1
    ring
  · field_simp

/-- §1.E. With the opposite sign of the term `|u|² t` in the phase the equation fails unless
`u = 0`: `iħ · (i mu²/2ħ) = -(ħ²/2m)(i mu/ħ)²` forces `u = 0`. -/
theorem boost_phase_sign (m u ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (h : I * ħ * (I * m * u ^ 2 / (2 * ħ)) = -((ħ : ℂ) ^ 2 / (2 * m)) * (I * m * u / ħ) ^ 2) :
    u = 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have e1 : I * ħ * (I * m * u ^ 2 / (2 * ħ)) = ((-(m * u ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast; field_simp
    rw [I_sq]; ring
  have e2 : -((ħ : ℂ) ^ 2 / (2 * m)) * (I * m * u / ħ) ^ 2 = ((m * u ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; field_simp
    rw [I_sq]; ring
  rw [e1, e2] at h
  have hr : -(m * u ^ 2 / 2) = m * u ^ 2 / 2 := by exact_mod_cast h
  have : m * u ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hm
  · exact pow_eq_zero_iff (by norm_num) |>.mp h0

/-! ### §2.H: the coherent state has a Poisson distribution of the particle number -/

section Poisson

open Real

/-- §2.H. The weights `e^{-s} sⁿ/n!` of the coherent state (`s = ‖ψ‖²`) add up to one. -/
theorem poisson_total (s : ℝ) : HasSum (fun n : ℕ => rexp (-s) * (s ^ n / n.factorial)) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) s).mul_left (rexp (-s))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  simpa using h

/-- §2.H. The mean particle number of the coherent state is `s = ‖ψ‖²`:
`∑ n e^{-s} sⁿ/n! = s`. -/
theorem poisson_mean (s : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (rexp (-s) * (s ^ n / n.factorial))) s := by
  have h := (poisson_total s).mul_left s
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert h using 1
  funext n
  rw [Nat.factorial_succ]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end Poisson

/-! ### §2.I: the ideal Bose gas -/

section BoseGas

open Real

/-- §2.I, (20.52). The trace over the occupation numbers of one mode is a geometric series:
`∑ₙ xⁿ = 1/(1 - x)` for `x = z e^{-βε}` in `[0, 1)` (Mathlib's geometric series). -/
theorem mode_partition (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => x ^ n) (1 / (1 - x)) := by
  simpa using hasSum_geometric_of_lt_one h0 h1

/-- §2.I. The mean occupation of one mode, `∑ n xⁿ / ∑ xⁿ = x/(1 - x) = 1/(x⁻¹ - 1)`. -/
theorem mode_occupation (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (∑' n : ℕ, (n : ℝ) * x ^ n) / (∑' n : ℕ, x ^ n) = x / (1 - x) ∧
    x / (1 - x) = 1 / (x⁻¹ - 1) := by
  have hx : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have h2 : (1 - x) ≠ 0 := by linarith
  constructor
  · rw [tsum_coe_mul_geometric_of_norm_lt_one hx, tsum_geometric_of_lt_one h0.le h1]
    field_simp
  · have : x⁻¹ - 1 = (1 - x) / x := by field_simp
    rw [this]
    field_simp

/-- §2.I. The Bose–Einstein distribution: with `x = z e^{-βε}`,
`x/(1 - x) = 1/(z⁻¹ e^{βε} - 1)`. -/
theorem bose_einstein (z β ε : ℝ) (hz : 0 < z) (h1 : z * rexp (-(β * ε)) < 1) :
    z * rexp (-(β * ε)) / (1 - z * rexp (-(β * ε))) = 1 / (z⁻¹ * rexp (β * ε) - 1) := by
  have hx : 0 < z * rexp (-(β * ε)) := mul_pos hz (exp_pos _)
  rw [(mode_occupation _ hx h1).2, mul_inv, ← Real.exp_neg, neg_neg]

/-- §2.I, §2.J. The logarithm of the partition function generates the averages: for one mode
`ln Z = -ln(1 - zq)`, and `z ∂_z ln Z = zq/(1 - zq)`. -/
theorem log_partition_fugacity (z q : ℝ) (h : z * q < 1) :
    HasDerivAt (fun w : ℝ => -Real.log (1 - w * q)) (q / (1 - z * q)) z ∧
    z * (q / (1 - z * q)) = z * q / (1 - z * q) := by
  have h2 : 1 - z * q ≠ 0 := by linarith
  refine ⟨?_, by ring⟩
  have h0 : HasDerivAt (fun w : ℝ => 1 - w * q) (-q) z := by
    simpa using ((hasDerivAt_id' z).mul_const q).const_sub 1
  have := (h0.log h2).neg
  convert this using 1
  field_simp

/-- §2.J. The occupation of a mode from its energy: `nₖ = -(1/β) ∂ln Z/∂εₖ`, for one mode with
`ln Z = -ln(1 - z e^{-βε})`. -/
theorem log_partition_energy (z β ε : ℝ) (hβ : β ≠ 0) (h : z * rexp (-(β * ε)) < 1) :
    HasDerivAt (fun e : ℝ => -Real.log (1 - z * rexp (-(β * e))))
      (-(β * (z * rexp (-(β * ε)) / (1 - z * rexp (-(β * ε)))))) ε ∧
    -(1 / β) * (-(β * (z * rexp (-(β * ε)) / (1 - z * rexp (-(β * ε))))))
      = z * rexp (-(β * ε)) / (1 - z * rexp (-(β * ε))) := by
  have h2 : 1 - z * rexp (-(β * ε)) ≠ 0 := by linarith
  refine ⟨?_, by field_simp⟩
  have h0 : HasDerivAt (fun e : ℝ => -(β * e)) (-β) ε := by
    have := (hasDerivAt_id' ε).const_mul (-β)
    simp only [mul_one] at this
    convert this using 1
    funext e; ring
  have h1 : HasDerivAt (fun e : ℝ => 1 - z * rexp (-(β * e))) (-(z * (rexp (-(β * ε)) * -β))) ε :=
    ((h0.exp).const_mul z).const_sub 1
  have := (h1.log h2).neg
  convert this using 1
  field_simp

/-- §2.I, (20.57). If `ln Z = C β^{-s}` at fixed fugacity (the scaling `k → k/√β` gives
`s = d/2`), then `E = -∂_β ln Z = s · ln Z/β`; since `PV = ln Z/β`, this is `E = (d/2) PV`. -/
theorem energy_pressure (C s β : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ => C * b ^ (-s)) (-(s * (C * β ^ (-s) / β))) β := by
  have h := (Real.hasDerivAt_rpow_const (x := β) (p := -s) (Or.inl hβ.ne')).const_mul C
  convert h using 1
  rw [Real.rpow_sub_one hβ.ne']
  ring

/-- §2.I, (20.57) for `d = 3`: `E = (3/2) PV`. -/
theorem energy_pressure_three (C β : ℝ) (hβ : 0 < β) :
    -deriv (fun b : ℝ => C * b ^ (-(3 / 2 : ℝ))) β = 3 / 2 * (C * β ^ (-(3 / 2 : ℝ)) / β) := by
  rw [(energy_pressure C (3 / 2) β hβ).deriv]; ring

/-- §2.I, the Legendre transform. Dividing `ln Z_n ≈ -βμn + βVP` by `βV` gives `P - μν` with
`ν = n/V` (the book prints `-βμn` inside the bracket). -/
theorem legendre_pressure (β V μ n P : ℝ) (hβ : β ≠ 0) (hV : V ≠ 0) :
    (-(β * μ * n) + β * V * P) / (β * V) = P - μ * (n / V) := by
  field_simp
  ring

/-- §2.I. The occupation of the mode `k = 0`: `n₀ = z/(1 - z)` is the same as
`z = n₀/(n₀ + 1)`, so `1 - z = 1/(n₀ + 1)`: a macroscopic `n₀` needs `z` within `1/n₀` of one. -/
theorem zero_mode (z n0 : ℝ) (hz : z < 1) (hn : 0 ≤ n0) :
    (z / (1 - z) = n0 ↔ z = n0 / (n0 + 1)) ∧ (z = n0 / (n0 + 1) → 1 - z = 1 / (n0 + 1)) := by
  have h1 : 1 - z ≠ 0 := by linarith
  have h2 : n0 + 1 ≠ 0 := by linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [div_eq_iff h1] at h
    rw [eq_div_iff h2]; linarith
  · rw [div_eq_iff h1]
    rw [eq_div_iff h2] at h; linarith
  · rw [h]; field_simp; ring

/-- §2.I. The series of `g_{3/2}(1) = ∑ ℓ^{-3/2}` converges, the one of `g₁(1) = ∑ ℓ^{-1}` does
not (Mathlib's test for `p`-series): this is the difference between `d = 3` and `d = 2`. -/
theorem bose_series :
    Summable (fun l : ℕ => 1 / (l : ℝ) ^ (3 / 2 : ℝ)) ∧
    ¬ Summable (fun l : ℕ => 1 / (l : ℝ) ^ (1 : ℝ)) := by
  constructor
  · exact Real.summable_one_div_nat_rpow.mpr (by norm_num)
  · rw [Real.summable_one_div_nat_rpow]; norm_num

/-- §2.I. `g_{3/2}(1) = ζ(3/2)`: Riemann's zeta function at `3/2` is the sum of the series
(Mathlib's `zeta_eq_tsum_one_div_nat_add_one_cpow`). -/
theorem bose_zeta :
    riemannZeta (3 / 2) = ∑' l : ℕ, 1 / ((l : ℂ) + 1) ^ (3 / 2 : ℂ) :=
  zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)

/-- §4, the last exercise. In `d = 2` the Bose function is `g₁(z) = ∑ z^ℓ/ℓ = -ln(1 - z)`
(Mathlib's series of the logarithm). -/
theorem bose_two_dim (z : ℝ) (hz : |z| < 1) :
    HasSum (fun l : ℕ => z ^ (l + 1) / (l + 1)) (-Real.log (1 - z)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one hz

/-- §4, the last exercise. `-ln(1 - z)` exceeds every bound as `z → 1`: for every density there
is a fugacity `z < 1`, so in `d = 2` nothing forces condensation. -/
theorem no_condensation_two_dim (M : ℝ) : ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ M < -Real.log (1 - z) := by
  refine ⟨1 - rexp (-(|M| + 1)), ?_, ?_, ?_⟩
  · have : rexp (-(|M| + 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := abs_nonneg M; linarith
    linarith
  · have := exp_pos (-(|M| + 1)); linarith
  · rw [sub_sub_cancel, Real.log_exp, neg_neg]
    have := le_abs_self M; linarith

/-- §2.I. The critical temperature: with the thermal wavelength `λ = √(2π/(mT))`,
`T_c = (2π/m)(ρ/G)^{2/3}` solves `ρ λ³ = G` (here `G = g_{3/2}(1)`). -/
theorem critical_temperature (m ρ G : ℝ) (hm : 0 < m) (hρ : 0 < ρ) (hG : 0 < G) :
    ρ * (2 * π / (m * (2 * π / m * (ρ / G) ^ (2 / 3 : ℝ)))) ^ (3 / 2 : ℝ) = G := by
  have hq : 0 < ρ / G := div_pos hρ hG
  have e : 2 * π / (m * (2 * π / m * (ρ / G) ^ (2 / 3 : ℝ))) = ((ρ / G) ^ (2 / 3 : ℝ))⁻¹ := by
    have : (ρ / G) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    field_simp
  rw [e, Real.inv_rpow (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
  norm_num
  field_simp

/-- §2.I. The condensate fraction: since `λ⁻³ = κ T^{3/2}` and `ρ = κ T_c^{3/2} G`,
`(ρ - λ⁻³ G)/ρ = 1 - (T/T_c)^{3/2}`. -/
theorem condensate_fraction (κ G T Tc : ℝ) (hκ : κ ≠ 0) (hG : G ≠ 0) (hT : 0 ≤ T) (hTc : 0 < Tc) :
    (κ * Tc ^ (3 / 2 : ℝ) * G - κ * T ^ (3 / 2 : ℝ) * G) / (κ * Tc ^ (3 / 2 : ℝ) * G)
      = 1 - (T / Tc) ^ (3 / 2 : ℝ) := by
  have h : Tc ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hTc _).ne'
  rw [Real.div_rpow hT hTc.le]
  field_simp

/-- §2.I. At `T = 0` everything is condensed and at `T = T_c` nothing is. -/
theorem condensate_ends (Tc : ℝ) (hTc : 0 < Tc) :
    1 - (0 / Tc) ^ (3 / 2 : ℝ) = 1 ∧ 1 - (Tc / Tc) ^ (3 / 2 : ℝ) = 0 := by
  constructor
  · rw [zero_div, Real.zero_rpow (by norm_num)]; ring
  · rw [div_self hTc.ne', Real.one_rpow]; ring

end BoseGas

end QMFock
