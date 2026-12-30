import Mathlib

/-!
# Hamiltonian mechanics: Legendre, the symplectic form, brackets and quantization (lesson `hamiltonian_quantum_transition`)

* **Legendre.** The Legendre transform of the kinetic energy `m v² / 2` is `p² / (2 m)`
  (`legendre_kinetic`); for the relativistic Lagrangian `-m c² √(1 - v²/c²)` it gives the energy
  `m c² / √(1 - v²/c²)`, whose square is `p² c² + m² c⁴` (`legendre_relativistic`).
* **The symplectic form.** Along a linearized Hamiltonian flow `M' = J S M`, with `S` symmetric,
  the derivative of `Mᵀ J M` is zero (`symplectic_derivative`), and the trace of `J S`, the
  divergence of the field, is zero (`hamiltonian_trace_zero`). In the plane `Mᵀ J M = (det M) J`
  (`plane_symplectic`), so the flow of the oscillator is symplectic (`oscillator_flow_symplectic`);
  in four dimensions a map can keep the volume without being symplectic (`volume_not_symplectic`).
  Here `Matrix.J` is Mathlib's matrix, the negative of the `J` of the page; both statements are
  the same for `J` and for `-J`.
* **Poisson brackets.** For two commuting derivations `Dq`, `Dp` of a commutative ring the bracket
  `Dq f * Dp g - Dp f * Dq g` is antisymmetric (`bracket_antisymm`), obeys Leibniz's rule
  (`bracket_leibniz`) and Jacobi's identity (`bracket_jacobi`); hence the bracket of two conserved
  quantities is conserved (`poisson_theorem`). For polynomials in `q`, `p` the bracket of the two
  coordinates is `1` (`canonical_bracket`).
* **The oscillator.** In the variables action and angle the energy is `ω I`
  (`action_angle_energy`), and the orbit of the energy `E` encloses the area `2 π E / ω`
  (`orbit_area`).
* **Quantization and its limits.** The commutator obeys the same two rules as the bracket
  (`commutator_leibniz`, `commutator_jacobi`). No matrices satisfy `Q P - P Q = c` with `c ≠ 0`
  (`ccr_no_matrices`); in any ring the relation gives `Qⁿ⁺¹ P - P Qⁿ⁺¹ = (n + 1) Qⁿ c`
  (`ccr_power`), so no elements of a normed algebra satisfy it either (`no_bounded_ccr`, Wielandt's
  argument). Multiplication by `x` and `-iħ d/dx` do satisfy it (`ccr_schrodinger`). The
  inequality behind the uncertainty relation is the Cauchy–Schwarz inequality (`robertson`). On
  quadratic polynomials commutators copy brackets exactly (`quadratic_exact`); on cubic ones they
  cannot: two ways to quantize `q² p²` differ by `c² / 3` (`groenewold`).

The flow itself is in `Flows.lean`: its existence, its derivative in the starting point, Liouville's
theorem for every `H` of class `C²` (RP `liouville-symplectic`, lesson `qm_math_toolbox`), Jacobi's
identity for functions of class `C²`, and Poincaré's recurrence theorem. Mathlib proves that a
symplectic matrix has the determinant one (`SymplecticGroup.det_eq_one`).
-/

open Real Matrix

namespace Hamilton

/-! ## The Legendre transformation -/

/-- **The Legendre transform of the kinetic energy.** The greatest value of `p v - m v² / 2` over
all velocities `v` is `p² / (2 m)`, taken at `v = p / m`. -/
theorem legendre_kinetic {m : ℝ} (hm : 0 < m) (p : ℝ) :
    IsGreatest (Set.range fun v : ℝ => p * v - m * v ^ 2 / 2)
      (p ^ 2 / (2 * m)) := by
  constructor
  · refine ⟨p / m, ?_⟩
    simp only
    field_simp
    ring
  · rintro _ ⟨v, rfl⟩
    simp only
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (p - m * v)]

/-- **The relativistic particle.** For `L = -m c² √(1 - v²/c²)` and `p = ∂L/∂v = m v / √(…)` the
Hamiltonian `p v - L` is `m c² / √(1 - v²/c²)`, and its square is `p² c² + m² c⁴`. -/
theorem legendre_relativistic {m c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    m * v / √(1 - v ^ 2 / c ^ 2) * v - (-(m * c ^ 2 * √(1 - v ^ 2 / c ^ 2)))
        = m * c ^ 2 / √(1 - v ^ 2 / c ^ 2)
      ∧ (m * c ^ 2 / √(1 - v ^ 2 / c ^ 2)) ^ 2
        = (m * v / √(1 - v ^ 2 / c ^ 2)) ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hlt : v ^ 2 < c ^ 2 := by
    have := abs_lt.mp hv
    nlinarith [abs_nonneg v]
  have hpos : 0 < 1 - v ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one hc2]
    exact hlt
  have hs : 0 < √(1 - v ^ 2 / c ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : √(1 - v ^ 2 / c ^ 2) ^ 2 = 1 - v ^ 2 / c ^ 2 := Real.sq_sqrt hpos.le
  set s := √(1 - v ^ 2 / c ^ 2) with hsdef
  have hs' : s ≠ 0 := hs.ne'
  have hc' : c ≠ 0 := hc.ne'
  have key : c ^ 2 * s ^ 2 = c ^ 2 - v ^ 2 := by
    rw [hsq]
    field_simp
  constructor
  · field_simp
    linear_combination m * key
  · field_simp
    linear_combination (-(m ^ 2)) * key

/-! ## The symplectic form -/

/-- **The algebra of Liouville's theorem.** If `M' = J S M` with `S` symmetric, the derivative of
`Mᵀ J M`, which is `M'ᵀ J M + Mᵀ J M'`, vanishes: the two terms are `Mᵀ S M` and `-Mᵀ S M`. -/
theorem symplectic_derivative {l R : Type*} [DecidableEq l] [Fintype l]
    [CommRing R] (M S : Matrix (l ⊕ l) (l ⊕ l) R) (hS : Sᵀ = S) :
    (J l R * S * M)ᵀ * J l R * M + Mᵀ * J l R * (J l R * S * M) = 0 := by
  have h1 : (J l R * S * M)ᵀ = -(Mᵀ * S * J l R) := by
    rw [transpose_mul, transpose_mul, hS, J_transpose]
    simp [Matrix.mul_assoc]
  have h2 : Mᵀ * S * J l R * J l R * M = -(Mᵀ * S * M) := by
    rw [Matrix.mul_assoc (Mᵀ * S), J_squared]
    simp
  have h3 : Mᵀ * J l R * (J l R * S * M) = -(Mᵀ * S * M) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Mᵀ, J_squared]
    simp [Matrix.mul_assoc]
  rw [h1, h3, Matrix.neg_mul, Matrix.neg_mul, h2]
  simp

/-- **A Hamiltonian field has no divergence.** The linear field `z ↦ J S z` with `S` symmetric
has the divergence `trace (J S) = 0`. -/
theorem hamiltonian_trace_zero {l : Type*} [DecidableEq l] [Fintype l]
    (S : Matrix (l ⊕ l) (l ⊕ l) ℝ) (hS : Sᵀ = S) : trace (J l ℝ * S) = 0 := by
  have h : trace (J l ℝ * S) = -trace (J l ℝ * S) := by
    calc trace (J l ℝ * S) = trace (J l ℝ * S)ᵀ := (trace_transpose _).symm
      _ = trace (S * -J l ℝ) := by rw [transpose_mul, hS, J_transpose]
      _ = -trace (S * J l ℝ) := by rw [Matrix.mul_neg, trace_neg]
      _ = -trace (J l ℝ * S) := by rw [trace_mul_comm]
  linarith

/-- The matrix of the form `dq ∧ dp` of the plane, in the coordinates `(q, p)`. -/
def J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- **In the plane, symplectic means area-preserving**: `Mᵀ J M = (det M) J` for every matrix. -/
theorem plane_symplectic (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Mᵀ * J₂ * M = M.det • J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- The flow of the oscillator `H = (q² + p²) / 2`, a rotation of the plane, is symplectic. -/
theorem oscillator_flow_symplectic (t : ℝ) :
    (!![cos t, sin t; -sin t, cos t] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * J₂
        * !![cos t, sin t; -sin t, cos t] = J₂ := by
  rw [plane_symplectic, Matrix.det_fin_two_of]
  have h : cos t * cos t - sin t * -sin t = 1 := by
    have := sin_sq_add_cos_sq t
    nlinarith
  rw [h, one_smul]

/-- The matrix of the form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂`, in the coordinates `(q₁, q₂, p₁, p₂)`. -/
def J₄ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- **Symplectic is more than volume-preserving.** The map that doubles `q₁` and halves `q₂` keeps
the volume of the four-dimensional phase space, but not the symplectic form. -/
theorem volume_not_symplectic :
    (Matrix.diagonal ![2, 1 / 2, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ).det = 1
      ∧ (Matrix.diagonal ![2, 1 / 2, 1, 1] : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * J₄
          * Matrix.diagonal ![2, 1 / 2, 1, 1] ≠ J₄ := by
  constructor
  · rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [J₄, Matrix.mul_apply, Matrix.diagonal] at h02

/-! ## Poisson brackets -/

section Bracket

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The bracket `∂f/∂q ∂g/∂p - ∂f/∂p ∂g/∂q` of two derivations `Dq`, `Dp` of a commutative ring. -/
def bracket (Dq Dp : Derivation R A A) (f g : A) : A :=
  Dq f * Dp g - Dp f * Dq g

variable (Dq Dp : Derivation R A A)

/-- The bracket is antisymmetric. -/
theorem bracket_antisymm (f g : A) : bracket Dq Dp f g = -bracket Dq Dp g f := by
  unfold bracket
  ring

/-- **Leibniz's rule**: the bracket with `f` is a derivation. -/
theorem bracket_leibniz (f g h : A) :
    bracket Dq Dp f (g * h) = bracket Dq Dp f g * h + g * bracket Dq Dp f h := by
  simp only [bracket, Derivation.leibniz, smul_eq_mul]
  ring

/-- **Jacobi's identity**, for two derivations that commute. -/
theorem bracket_jacobi (comm : ∀ f, Dq (Dp f) = Dp (Dq f)) (f g h : A) :
    bracket Dq Dp f (bracket Dq Dp g h) + bracket Dq Dp g (bracket Dq Dp h f)
      + bracket Dq Dp h (bracket Dq Dp f g) = 0 := by
  simp only [bracket, map_sub, Derivation.leibniz, smul_eq_mul, comm]
  ring

/-- **Poisson's theorem.** If `F` and `G` are conserved, `{F, H} = 0` and `{G, H} = 0`, then so is
their bracket `{F, G}`. -/
theorem poisson_theorem (comm : ∀ f, Dq (Dp f) = Dp (Dq f)) {F G H : A}
    (hF : bracket Dq Dp F H = 0) (hG : bracket Dq Dp G H = 0) :
    bracket Dq Dp (bracket Dq Dp F G) H = 0 := by
  have j := bracket_jacobi Dq Dp comm F G H
  have hH : bracket Dq Dp H F = 0 := by rw [bracket_antisymm, hF, neg_zero]
  have z : ∀ f : A, bracket Dq Dp f 0 = 0 := by
    intro f
    simp [bracket]
  rw [hG, hH, z, z, zero_add, zero_add] at j
  rw [bracket_antisymm, j, neg_zero]

end Bracket

/-- **The canonical bracket** `{q, p} = 1`, for polynomials in the two variables `q = X 0` and
`p = X 1` with their partial derivatives. -/
theorem canonical_bracket :
    bracket (MvPolynomial.pderiv (0 : Fin 2))
      (MvPolynomial.pderiv (1 : Fin 2))
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (MvPolynomial.X 1) = 1 := by
  simp [bracket, MvPolynomial.pderiv_X]

/-! ## The oscillator in the variables action and angle -/

/-- With `q = √(2 I / (m ω)) sin φ` and `p = √(2 I m ω) cos φ` the energy of the oscillator
`p² / (2 m) + m ω² q² / 2` is `ω I`: it does not contain the angle `φ`. -/
theorem action_angle_energy {m ω I : ℝ} (hm : 0 < m) (hω : 0 < ω) (hI : 0 ≤ I)
    (φ : ℝ) :
    (√(2 * I * m * ω) * cos φ) ^ 2 / (2 * m)
        + m * ω ^ 2 * (√(2 * I / (m * ω)) * sin φ) ^ 2 / 2
      = ω * I := by
  have h1 : √(2 * I * m * ω) ^ 2 = 2 * I * m * ω := Real.sq_sqrt (by positivity)
  have h2 : √(2 * I / (m * ω)) ^ 2 = 2 * I / (m * ω) := Real.sq_sqrt (by positivity)
  rw [mul_pow, mul_pow, h1, h2]
  have hs := sin_sq_add_cos_sq φ
  field_simp
  linear_combination I * hs

/-- The orbit of the energy `E` is an ellipse with the half-axes `√(2 E / (m ω²))` and `√(2 m E)`;
its area is `2 π E / ω`, which is `2 π` times the action. -/
theorem orbit_area {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 ≤ E) :
    π * (√(2 * E / (m * ω ^ 2)) * √(2 * m * E)) = 2 * π * E / ω := by
  rw [← Real.sqrt_mul (by positivity)]
  have e : 2 * E / (m * ω ^ 2) * (2 * m * E) = (2 * E / ω) ^ 2 := by
    field_simp
  rw [e, Real.sqrt_sq (by positivity)]
  ring

/-! ## The step to quantum mechanics -/

/-- The commutator obeys Leibniz's rule, as the Poisson bracket does. -/
theorem commutator_leibniz {A : Type*} [Ring A] (a b c : A) :
    a * (b * c) - b * c * a = (a * b - b * a) * c + b * (a * c - c * a) := by
  noncomm_ring

/-- The commutator obeys Jacobi's identity, as the Poisson bracket does. -/
theorem commutator_jacobi {A : Type*} [Ring A] (a b c : A) :
    (a * (b * c - c * b) - (b * c - c * b) * a) + (b * (c * a - a * c) - (c * a - a * c) * b)
      + (c * (a * b - b * a) - (a * b - b * a) * c) = 0 := by
  noncomm_ring

/-- **No matrices.** Square matrices `Q`, `P` cannot satisfy `Q P - P Q = c · 1` with `c ≠ 0`:
the trace of a commutator is zero, and the trace of `c · 1` is `c n`. -/
theorem ccr_no_matrices {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q P : Matrix n n ℂ) {c : ℂ}
    (h : Q * P - P * Q = c • (1 : Matrix n n ℂ)) : c = 0 := by
  have t := congrArg trace h
  rw [trace_sub, trace_mul_comm, sub_self, trace_smul, trace_one, smul_eq_mul] at t
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases mul_eq_zero.mp t.symm with h0 | h0
  · exact h0
  · exact absurd h0 hn

/-- If `Q P - P Q = c` and `c` commutes with `Q`, then `Qⁿ⁺¹ P - P Qⁿ⁺¹ = (n + 1) Qⁿ c`. -/
theorem ccr_power {A : Type*} [Ring A] {Q P c : A} (h : Q * P - P * Q = c)
    (hc : c * Q = Q * c) (n : ℕ) :
    Q ^ (n + 1) * P - P * Q ^ (n + 1) = (n + 1) • (Q ^ n * c) := by
  induction n with
  | zero => simpa using h
  | succ k ih =>
    have hck : ∀ j : ℕ, c * Q ^ j = Q ^ j * c := by
      intro j
      induction j with
      | zero => simp
      | succ i hi => rw [pow_succ, ← mul_assoc, hi, mul_assoc, hc, ← mul_assoc]
    have e : Q ^ (k + 1 + 1) * P - P * Q ^ (k + 1 + 1)
        = Q * (Q ^ (k + 1) * P - P * Q ^ (k + 1)) + (Q * P - P * Q) * Q ^ (k + 1) := by
      rw [pow_succ' Q (k + 1)]
      noncomm_ring
    rw [e, ih, h, hck (k + 1), mul_smul_comm, ← mul_assoc, ← pow_succ' Q k]
    exact (succ_nsmul _ _).symm

/-- **No bounded operators** (Wintner 1947, Wielandt 1949). In a normed algebra no two elements
satisfy `Q P - P Q = 1`. By `ccr_power` the norm of `(n + 1) Qⁿ` is at most `2 ‖Qⁿ‖ ‖Q‖ ‖P‖`, so
either some power of `Q` vanishes, and then all lower ones do, or `n + 1 ≤ 2 ‖Q‖ ‖P‖` for every
`n`. -/
theorem no_bounded_ccr {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [Nontrivial A] (Q P : A) :
    Q * P - P * Q ≠ 1 := by
  intro h
  have key : ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) = ((n : ℝ) + 1) • Q ^ n := by
    intro n
    have := ccr_power h (by simp) n
    rw [this, mul_one]
    norm_cast
  by_cases hz : ∃ n : ℕ, Q ^ n = 0
  · classical
    have hmin : ∀ m, m < Nat.find hz → Q ^ m ≠ 0 := fun m hm => Nat.find_min hz hm
    have hspec := Nat.find_spec hz
    set N := Nat.find hz with hN
    cases hN' : N with
    | zero =>
      rw [hN', pow_zero] at hspec
      exact one_ne_zero hspec
    | succ k =>
      have hk : Q ^ k ≠ 0 := hmin k (by omega)
      have := key k
      rw [hN'] at hspec
      rw [hspec, zero_mul, mul_zero, sub_zero] at this
      have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      exact hk ((smul_eq_zero.mp this.symm).resolve_left hpos)
  · have hne : ∀ n : ℕ, Q ^ n ≠ 0 := fun n h0 => hz ⟨n, h0⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
    have hpos : 0 < ‖Q ^ n‖ := norm_pos_iff.mpr (hne n)
    have h1 : ‖((n : ℝ) + 1) • Q ^ n‖ = ((n : ℝ) + 1) * ‖Q ^ n‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖Q ^ (n + 1) * P - P * Q ^ (n + 1)‖ ≤ 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by
      have a1 : ‖Q ^ (n + 1)‖ ≤ ‖Q ^ n‖ * ‖Q‖ := by
        rw [pow_succ]
        exact norm_mul_le _ _
      calc ‖Q ^ (n + 1) * P - P * Q ^ (n + 1)‖
          ≤ ‖Q ^ (n + 1) * P‖ + ‖P * Q ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ ‖Q ^ (n + 1)‖ * ‖P‖ + ‖P‖ * ‖Q ^ (n + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖Q ^ n‖ * ‖Q‖ * ‖P‖ + ‖P‖ * (‖Q ^ n‖ * ‖Q‖) := by
            gcongr
        _ = 2 * ‖Q‖ * ‖P‖ * ‖Q ^ n‖ := by ring
    rw [key n, h1] at h2
    have h3 : (n : ℝ) + 1 ≤ 2 * ‖Q‖ * ‖P‖ := le_of_mul_le_mul_right h2 hpos
    linarith

/-- **Schrödinger's operators.** With `Q` the multiplication by `x` and `P = -iħ d/dx`, the
commutator applied to a differentiable `f` is `Q P f - P Q f = iħ f`. -/
theorem ccr_schrodinger {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (ħ : ℝ)
    (hf : HasDerivAt f f' x) :
    (x : ℂ) * (-(Complex.I * ħ) * f')
        - -(Complex.I * ħ) * deriv (fun y : ℝ => (y : ℂ) * f y) x
      = Complex.I * ħ * f x := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * f y) (1 * f x + x * f') x := h1.mul hf
  rw [h2.deriv]
  ring

/-- **Robertson's inequality.** For symmetric operators `A`, `B` and any state `ψ`, the mean of
the commutator is at most `2 ‖A ψ‖ ‖B ψ‖`: the Cauchy–Schwarz inequality, used twice. With
`A - ⟨A⟩` and `B - ⟨B⟩` in place of `A` and `B` it is the uncertainty relation. -/
theorem robertson {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →ₗ[ℂ] E) (hA : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    (hB : ∀ x y, inner ℂ (B x) y = inner ℂ x (B y)) (ψ : E) :
    ‖inner ℂ ψ (A (B ψ) - B (A ψ))‖ ≤ 2 * ‖A ψ‖ * ‖B ψ‖ := by
  have e1 : inner ℂ ψ (A (B ψ)) = inner ℂ (A ψ) (B ψ) := (hA ψ (B ψ)).symm
  have e2 : inner ℂ ψ (B (A ψ)) = inner ℂ (B ψ) (A ψ) := (hB ψ (A ψ)).symm
  rw [inner_sub_right, e1, e2]
  calc ‖inner ℂ (A ψ) (B ψ) - inner ℂ (B ψ) (A ψ)‖
      ≤ ‖inner ℂ (A ψ) (B ψ)‖ + ‖inner ℂ (B ψ) (A ψ)‖ := norm_sub_le _ _
    _ ≤ ‖A ψ‖ * ‖B ψ‖ + ‖B ψ‖ * ‖A ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * ‖A ψ‖ * ‖B ψ‖ := by ring

/-- **Quadratic polynomials quantize exactly.** With `Q P - P Q = c` central, the commutators of
`Q²`, `P²` and `Q P + P Q` (twice the symmetric product) are `c` times the operators of their
Poisson brackets: `{q², p²} = 4 q p`, `{q², q p} = 2 q²`, `{q p, p²} = 2 p²`. -/
theorem quadratic_exact {A : Type*} [Ring A] {Q P c : A}
    (h : Q * P - P * Q = c) (hQ : c * Q = Q * c) (hP : c * P = P * c) :
    Q ^ 2 * P ^ 2 - P ^ 2 * Q ^ 2 = 2 • (c * (Q * P + P * Q))
      ∧ Q ^ 2 * (Q * P + P * Q) - (Q * P + P * Q) * Q ^ 2 = 4 • (c * Q ^ 2)
      ∧ (Q * P + P * Q) * P ^ 2 - P ^ 2 * (Q * P + P * Q) = 4 • (c * P ^ 2) := by
  have pq : P * Q = Q * P - c := by
    rw [← h]
    abel
  have pq' : ∀ x : A, P * (Q * x) = Q * (P * x) - c * x := by
    intro x
    rw [← mul_assoc, pq, sub_mul, mul_assoc]
  have cq' : ∀ x : A, c * (Q * x) = Q * (c * x) := by
    intro x
    rw [← mul_assoc, hQ, mul_assoc]
  have cp' : ∀ x : A, c * (P * x) = P * (c * x) := by
    intro x
    rw [← mul_assoc, hP, mul_assoc]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [pow_two, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pq, pq', hQ, hP, cq', cp']
    abel

/-- **Groenewold's obstruction.** Classically `{q³, p³} / 9 = {q² p, q p²} / 3 = q² p²`. With
`Q P - P Q = c` central, the two commutators that should both give `c` times the operator of
`q² p²` differ: `4 [Q³, P³] - 3 [Q² P + P Q², Q P² + P² Q] = 12 c³`, that is, the two candidates
differ by `c² / 3`. So no rule can turn all brackets of polynomials into commutators. -/
theorem groenewold {A : Type*} [Ring A] {Q P c : A} (h : Q * P - P * Q = c)
    (hQ : c * Q = Q * c) (hP : c * P = P * c) :
    4 • (Q ^ 3 * P ^ 3 - P ^ 3 * Q ^ 3)
      - 3 • ((Q ^ 2 * P + P * Q ^ 2) * (Q * P ^ 2 + P ^ 2 * Q)
          - (Q * P ^ 2 + P ^ 2 * Q) * (Q ^ 2 * P + P * Q ^ 2))
      = 12 • c ^ 3 := by
  have pq : P * Q = Q * P - c := by
    rw [← h]
    abel
  have pq' : ∀ x : A, P * (Q * x) = Q * (P * x) - c * x := by
    intro x
    rw [← mul_assoc, pq, sub_mul, mul_assoc]
  have cq' : ∀ x : A, c * (Q * x) = Q * (c * x) := by
    intro x
    rw [← mul_assoc, hQ, mul_assoc]
  have cp' : ∀ x : A, c * (P * x) = P * (c * x) := by
    intro x
    rw [← mul_assoc, hP, mul_assoc]
  simp only [pow_three, pow_two, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pq, pq', hQ, hP,
    cq', cp']
  abel

end Hamilton
