/-
Linear systems and the exponential of a matrix (lesson `linear_systems_matrix_exponential`).

* `exp_solves`, `exp_unique`: in a real Banach algebra `Y' = A Y`, `Y(0) = 1` has the solution
  `e^{tA}` and no other; `exp_solves_vector`, `exp_unique_vector` say the same for `y' = A y`.
* Closed formulas from one algebraic identity: `exp_of_sq` (`A² = -K`), `exp_of_double_root`,
  `exp_of_two_roots`, `exp_of_complex_pair`, `exp_of_cube` (Rodrigues), `exp_of_cube_hyp`,
  `exp_jordan3`, `exp_of_split`.
* The plane: rotation, shear, boost; the trace-free case `exp_planar`.
* Liouville: `det_exp`, `det (e^A) = e^{tr A}` for every real square matrix (a TODO of Mathlib).
* The spectrum decides the growth: `spectrum_exp` (every eigenvalue of `e^A` is `e^λ` with an
  eigenvalue `λ` of `A`) and `growth_bound` (`‖e^{tA}‖ ≤ M e^{ωt}` for every `ω` larger than the
  real parts of the eigenvalues), for matrices and every finite-dimensional complex algebra.
* Bridges to the other files: Jacobi fields (`Comparison`), transport along a parallel and a
  horocycle and the rotation about an axis (`Transport`), Nil and the cat map (`Thurston`), the
  boost (`HyperbolicQuantum`), linear Hamiltonian flows (`Hamilton`), the exceptional point
  (`Reflections`), the worked matrix of lesson `normal_forms_jordan_schur` (`NormalForms`).
-/
import Mathlib
import SpaceLean.Comparison
import SpaceLean.Transport
import SpaceLean.Thurston
import SpaceLean.HyperbolicQuantum
import SpaceLean.Hamilton
import SpaceLean.Reflections
import SpaceLean.NormalForms

open NormedSpace

namespace MatrixExp

/-! ## The equation and its only solution -/

section General
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_unique (A : 𝔸) (Y : ℝ → 𝔸) (hY : ∀ t, HasDerivAt Y (A * Y t) t)
    (h0 : Y 0 = 1) (t : ℝ) : Y t = exp (t • A) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hc : ∀ s : ℝ, Commute A (exp (s • (-A))) := fun s =>
    (((Commute.refl A).neg_right).smul_right s).exp_right
  have hZ : ∀ s : ℝ, HasDerivAt (fun u : ℝ => exp (u • (-A)) * Y u) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const' (-A) s).mul (hY s)
    have e : (-A) * exp (s • (-A)) * Y s + exp (s • (-A)) * (A * Y s) = 0 := by
      rw [← mul_assoc (exp (s • (-A))) A, ← (hc s).eq]; noncomm_ring
    rw [e] at h
    exact h
  have hd : Differentiable ℝ (fun u : ℝ => exp (u • (-A)) * Y u) :=
    fun u => (hZ u).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hd (fun u => (hZ u).deriv) t 0
  have h1 : exp (t • (-A)) * Y t = 1 := by
    simpa [h0] using hconst
  have h2 : exp (t • A) * exp (t • (-A)) = 1 := by
    rw [← exp_add_of_commute ((((Commute.refl A).neg_right).smul_right t).smul_left t)]
    simp
  calc Y t = exp (t • A) * exp (t • (-A)) * Y t := by rw [h2, one_mul]
    _ = exp (t • A) * (exp (t • (-A)) * Y t) := mul_assoc _ _ _
    _ = exp (t • A) := by rw [h1, mul_one]

theorem exp_of_sq (A : 𝔸) (K : ℝ) (hA : A * A = (-K) • (1 : 𝔸)) (c s : ℝ → ℝ)
    (hs : ∀ t, HasDerivAt s (c t) t) (hc : ∀ t, HasDerivAt c (-K * s t) t)
    (hs0 : s 0 = 0) (hc0 : c 0 = 1) (t : ℝ) :
    exp (t • A) = c t • (1 : 𝔸) + s t • A := by
  symm
  refine exp_unique A (fun u => c u • (1 : 𝔸) + s u • A) ?_ ?_ t
  · intro u
    have h1 := ((hc u).smul_const (1 : 𝔸)).add ((hs u).smul_const A)
    convert h1 using 1
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, hA]
    module
  · simp [hs0, hc0]

theorem hasDerivAt_exp_mul (lam u : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (lam * u)) (lam * Real.exp (lam * u)) u :=
  (((hasDerivAt_id u).const_mul lam).exp).congr_deriv (by simp [mul_comm])

/-- A double root: `(A - λ)² = 0` gives `e^{tA} = e^{λt}(1 + t(A - λ))`. -/
theorem exp_of_double_root (A : 𝔸) (lam : ℝ) (hA : (A - lam • 1) * (A - lam • 1) = 0) (t : ℝ) :
    exp (t • A) = Real.exp (lam * t) • (1 + t • (A - lam • 1)) := by
  symm
  refine exp_unique A (fun u => Real.exp (lam * u) • (1 + u • (A - lam • (1:𝔸)))) ?_ ?_ t
  · intro u
    have h1 := hasDerivAt_exp_mul lam u
    have h2 : HasDerivAt (fun u : ℝ => (1:𝔸) + u • (A - lam • (1:𝔸))) (A - lam • 1) u := by
      simpa using ((hasDerivAt_id u).smul_const (A - lam • (1:𝔸))).const_add (1:𝔸)
    have h := h1.smul h2
    have hAN : A * (A - lam • (1:𝔸)) = lam • (A - lam • 1) := by
      have := hA; rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at this; exact this
    convert h using 1
    rw [mul_smul_comm, mul_add, mul_one, mul_smul_comm, hAN]
    module
  · simp

/-- Two distinct real roots: `(A - λ)(A - μ) = 0`. -/
theorem exp_of_two_roots (A : 𝔸) (lam mu : ℝ) (hne : lam ≠ mu)
    (hA : (A - lam • 1) * (A - mu • 1) = 0) (t : ℝ) :
    exp (t • A) = (Real.exp (lam * t) / (lam - mu)) • (A - mu • 1)
      - (Real.exp (mu * t) / (lam - mu)) • (A - lam • 1) := by
  symm
  refine exp_unique A (fun u => (Real.exp (lam * u) / (lam - mu)) • (A - mu • (1:𝔸))
      - (Real.exp (mu * u) / (lam - mu)) • (A - lam • (1:𝔸))) ?_ ?_ t
  · intro u
    have h1 := ((hasDerivAt_exp_mul lam u).div_const (lam - mu)).smul_const (A - mu • (1:𝔸))
    have h2 := ((hasDerivAt_exp_mul mu u).div_const (lam - mu)).smul_const (A - lam • (1:𝔸))
    have h := h1.sub h2
    have hA' : (A - mu • (1:𝔸)) * (A - lam • 1) = 0 := by
      have e : (A - mu • (1:𝔸)) * (A - lam • 1) = (A - lam • 1) * (A - mu • 1) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
        module
      rw [e, hA]
    have h_mu : A * (A - mu • (1:𝔸)) = lam • (A - mu • 1) := by
      have := hA; rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at this; exact this
    have h_lam : A * (A - lam • (1:𝔸)) = mu • (A - lam • 1) := by
      have := hA'; rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at this; exact this
    convert h using 1
    rw [mul_sub, mul_smul_comm, mul_smul_comm, h_mu, h_lam]
    module
  · have h : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    show (Real.exp (lam * 0) / (lam - mu)) • (A - mu • (1:𝔸))
      - (Real.exp (mu * 0) / (lam - mu)) • (A - lam • (1:𝔸)) = 1
    simp only [mul_zero, Real.exp_zero]
    have e : (1 / (lam - mu)) • (A - mu • (1:𝔸)) - (1 / (lam - mu)) • (A - lam • (1:𝔸))
        = ((lam - mu) / (lam - mu)) • (1:𝔸) := by module
    rw [e, div_self h, one_smul]

/-- Rodrigues: `A³ = -ω² A`. -/
theorem exp_of_cube (A : 𝔸) (w : ℝ) (hw : w ≠ 0) (hA : A * A * A = (-(w ^ 2)) • A) (t : ℝ) :
    exp (t • A) = 1 + (Real.sin (w * t) / w) • A + ((1 - Real.cos (w * t)) / w ^ 2) • (A * A) := by
  symm
  refine exp_unique A (fun u => (1:𝔸) + (Real.sin (w * u) / w) • A
      + ((1 - Real.cos (w * u)) / w ^ 2) • (A * A)) ?_ ?_ t
  · intro u
    have hs : HasDerivAt (fun u : ℝ => Real.sin (w * u) / w) (Real.cos (w * u)) u :=
      ((((hasDerivAt_id u).const_mul w).sin).div_const w).congr_deriv (by
        simp only [id, mul_one]; field_simp)
    have hc : HasDerivAt (fun u : ℝ => (1 - Real.cos (w * u)) / w ^ 2) (Real.sin (w * u) / w) u :=
      (((((hasDerivAt_id u).const_mul w).cos).const_sub 1).div_const (w ^ 2)).congr_deriv (by
        simp only [id, mul_one]; field_simp)
    have h := ((hs.smul_const A).const_add (1:𝔸)).add (hc.smul_const (A * A))
    convert h using 1
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← mul_assoc, hA]
    have e : ((1 - Real.cos (w * u)) / w ^ 2) • ((-(w ^ 2)) • A) = (-(1 - Real.cos (w * u))) • A := by
      rw [smul_smul]; congr 1; field_simp
    rw [e]
    module
  · simp

/-- A Jordan block of order three: `N³ = 0`. -/
theorem exp_jordan3 (N : 𝔸) (hN : N * N * N = 0) (lam t : ℝ) :
    exp (t • (lam • (1:𝔸) + N)) = Real.exp (lam * t) • (1 + t • N + (t ^ 2 / 2) • (N * N)) := by
  symm
  refine exp_unique (lam • (1:𝔸) + N)
    (fun u => Real.exp (lam * u) • ((1:𝔸) + u • N + (u ^ 2 / 2) • (N * N))) ?_ ?_ t
  · intro u
    have h1 := hasDerivAt_exp_mul lam u
    have h2 : HasDerivAt (fun u : ℝ => (1:𝔸) + u • N + (u ^ 2 / 2) • (N * N)) (N + u • (N * N)) u := by
      have ha := ((hasDerivAt_id u).smul_const N).const_add (1:𝔸)
      have hb := (((hasDerivAt_id u).pow 2).div_const 2).smul_const (N * N)
      have hab := ha.add hb
      convert hab using 1
      · funext y; simp
      · simp
    have h := h1.smul h2
    convert h using 1
    rw [mul_smul_comm, add_mul, smul_mul_assoc, one_mul]
    simp only [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hN, smul_zero, add_zero]
    module
  · simp


/-- **Existence.** `t ↦ e^{tA}` solves `Y' = A Y`. -/
theorem exp_solves (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • A)) (A * exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

/-- The group law: `e^{(s+t)A} = e^{sA} e^{tA}`. -/
theorem exp_group (A : 𝔸) (s t : ℝ) : exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl A).smul_right t).smul_left s)

/-- The inverse: `e^{tA} e^{-tA} = 1`. -/
theorem exp_inverse (A : 𝔸) (t : ℝ) : exp (t • A) * exp ((-t) • A) = 1 := by
  rw [← exp_group]; simp

/-- A complex pair of roots `a ± ib`: `(A - a)² = -b²` gives
`e^{tA} = e^{at}(cos bt + (sin bt / b)(A - a))`. -/
theorem exp_of_complex_pair (A : 𝔸) (a b : ℝ) (hb : b ≠ 0)
    (hA : (A - a • 1) * (A - a • 1) = (-(b ^ 2)) • (1 : 𝔸)) (t : ℝ) :
    exp (t • A) = Real.exp (a * t) •
      (Real.cos (b * t) • (1 : 𝔸) + (Real.sin (b * t) / b) • (A - a • 1)) := by
  symm
  refine exp_unique A (fun u => Real.exp (a * u) •
      (Real.cos (b * u) • (1 : 𝔸) + (Real.sin (b * u) / b) • (A - a • (1 : 𝔸)))) ?_ ?_ t
  · intro u
    obtain ⟨B, hB⟩ : ∃ B : 𝔸, B = A - a • (1 : 𝔸) := ⟨_, rfl⟩
    rw [← hB] at hA ⊢
    have hAB : A = B + a • (1 : 𝔸) := by rw [hB]; abel
    have h1 := hasDerivAt_exp_mul a u
    have hs : HasDerivAt (fun u : ℝ => Real.sin (b * u) / b) (Real.cos (b * u)) u :=
      ((((hasDerivAt_id u).const_mul b).sin).div_const b).congr_deriv (by
        simp only [id, mul_one]; field_simp)
    have hc : HasDerivAt (fun u : ℝ => Real.cos (b * u)) (-(b * Real.sin (b * u))) u :=
      (((hasDerivAt_id u).const_mul b).cos).congr_deriv (by simp only [id, mul_one]; ring)
    have h2 : HasDerivAt (fun u : ℝ => Real.cos (b * u) • (1 : 𝔸) + (Real.sin (b * u) / b) • B)
        ((-(b * Real.sin (b * u))) • (1 : 𝔸) + Real.cos (b * u) • B) u :=
      (hc.smul_const (1 : 𝔸)).add (hs.smul_const B)
    have h := h1.smul h2
    convert h using 1
    have key : A * (Real.cos (b * u) • (1 : 𝔸) + (Real.sin (b * u) / b) • B)
        = Real.cos (b * u) • B + (-(b * Real.sin (b * u))) • (1 : 𝔸)
          + a • (Real.cos (b * u) • (1 : 𝔸) + (Real.sin (b * u) / b) • B) := by
      have e : (Real.sin (b * u) / b) • ((-(b ^ 2)) • (1 : 𝔸)) = (-(b * Real.sin (b * u))) • (1 : 𝔸) := by
        rw [smul_smul]; congr 1; field_simp
      rw [hAB, add_mul, mul_add, mul_smul_comm, mul_smul_comm, mul_one, hA, e, smul_mul_assoc, one_mul]
    rw [mul_smul_comm, key]
    module
  · simp

/-- The hyperbolic twin of Rodrigues' formula: `A³ = ω² A` gives
`e^{tA} = 1 + (sinh ωt / ω) A + ((cosh ωt - 1)/ω²) A²`. -/
theorem exp_of_cube_hyp (A : 𝔸) (w : ℝ) (hw : w ≠ 0) (hA : A * A * A = (w ^ 2) • A) (t : ℝ) :
    exp (t • A) = 1 + (Real.sinh (w * t) / w) • A + ((Real.cosh (w * t) - 1) / w ^ 2) • (A * A) := by
  symm
  refine exp_unique A (fun u => (1:𝔸) + (Real.sinh (w * u) / w) • A
      + ((Real.cosh (w * u) - 1) / w ^ 2) • (A * A)) ?_ ?_ t
  · intro u
    have hs : HasDerivAt (fun u : ℝ => Real.sinh (w * u) / w) (Real.cosh (w * u)) u :=
      ((((hasDerivAt_id u).const_mul w).sinh).div_const w).congr_deriv (by
        simp only [id, mul_one]; field_simp)
    have hc : HasDerivAt (fun u : ℝ => (Real.cosh (w * u) - 1) / w ^ 2) (Real.sinh (w * u) / w) u :=
      (((((hasDerivAt_id u).const_mul w).cosh).sub_const 1).div_const (w ^ 2)).congr_deriv (by
        simp only [id, mul_one]; field_simp)
    have h := ((hs.smul_const A).const_add (1:𝔸)).add (hc.smul_const (A * A))
    convert h using 1
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← mul_assoc, hA]
    have e : ((Real.cosh (w * u) - 1) / w ^ 2) • ((w ^ 2) • A) = (Real.cosh (w * u) - 1) • A := by
      rw [smul_smul]; congr 1; field_simp
    rw [e]
    module
  · simp

/-- A double root `a` with a nilpotent part and a simple root `b`: with `E₂ + E₁ = 1`,
`A E₂ = a E₂ + N`, `A N = a N`, `A E₁ = b E₁`,
`e^{tA} = e^{at}(E₂ + tN) + e^{bt} E₁`. -/
theorem exp_of_split (A E1 E2 N : 𝔸) (a b : ℝ) (h1 : E2 + E1 = 1)
    (hE2 : A * E2 = a • E2 + N) (hN : A * N = a • N) (hE1 : A * E1 = b • E1) (t : ℝ) :
    exp (t • A) = Real.exp (a * t) • (E2 + t • N) + Real.exp (b * t) • E1 := by
  symm
  refine exp_unique A (fun u => Real.exp (a * u) • (E2 + u • N) + Real.exp (b * u) • E1) ?_ ?_ t
  · intro u
    have ha := hasDerivAt_exp_mul a u
    have hb := hasDerivAt_exp_mul b u
    have h2 : HasDerivAt (fun u : ℝ => E2 + u • N) N u := by
      simpa using ((hasDerivAt_id u).smul_const N).const_add E2
    have h := (ha.smul h2).add (hb.smul_const E1)
    convert h using 1
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_add, mul_smul_comm, hE2, hN, hE1]
    module
  · simp [h1]

end General

section Vector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `y(t) = e^{tA} y₀` solves `y' = A y`. -/
theorem exp_solves_vector (A : E →L[ℝ] E) (y0 : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • A) y0) (A (exp (t • A) y0)) t := by
  have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t y0)
  simpa using h

/-- **Uniqueness for the vector equation.** If `y' = A y`, then `y(t) = e^{tA} y(0)`. -/
theorem exp_unique_vector (A : E →L[ℝ] E) (y : ℝ → E) (hy : ∀ t, HasDerivAt y (A (y t)) t)
    (t : ℝ) : y t = exp (t • A) (y 0) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hc : ∀ s : ℝ, Commute A (exp (s • (-A))) := fun s =>
    (((Commute.refl A).neg_right).smul_right s).exp_right
  have hZ : ∀ s : ℝ, HasDerivAt (fun u : ℝ => exp (u • (-A)) (y u)) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const' (-A) s).clm_apply (hy s)
    have e : ((-A) * exp (s • (-A))) (y s) + exp (s • (-A)) (A (y s)) = 0 := by
      have h3 : exp (s • (-A)) (A (y s)) = (exp (s • (-A)) * A) (y s) := rfl
      rw [h3, ← (hc s).eq]
      simp
    rw [e] at h
    exact h
  have hd : Differentiable ℝ (fun u : ℝ => exp (u • (-A)) (y u)) :=
    fun u => (hZ u).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hd (fun u => (hZ u).deriv) t 0
  have h1 : exp (t • (-A)) (y t) = y 0 := by
    simpa using hconst
  have h2 : exp (t • A) * exp (t • (-A)) = 1 := by
    rw [← exp_add_of_commute ((((Commute.refl A).neg_right).smul_right t).smul_left t)]
    simp
  calc y t = (exp (t • A) * exp (t • (-A))) (y t) := by rw [h2]; rfl
    _ = exp (t • A) (exp (t • (-A)) (y t)) := rfl
    _ = exp (t • A) (y 0) := by rw [h1]

end Vector

section Complex
theorem euler (t : ℝ) : exp (t • Complex.I) = Real.cos t • (1:ℂ) + Real.sin t • Complex.I :=
  exp_of_sq Complex.I 1 (by simp) Real.cos Real.sin (fun t => Real.hasDerivAt_sin t)
    (fun t => by simpa using Real.hasDerivAt_cos t) Real.sin_zero Real.cos_zero t
end Complex

section TwoByTwo
open Matrix
open scoped Matrix.Norms.Operator

theorem sq_of_trace_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.trace = 0) :
    A * A = (-A.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h' : A 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at h; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h'] <;> ring

theorem exp_rotation (t : ℝ) :
    exp (t • !![(0:ℝ), -1; 1, 0]) = !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := by
  have h := exp_of_sq (!![(0:ℝ), -1; 1, 0]) 1 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    Real.cos Real.sin (fun t => Real.hasDerivAt_sin t)
    (fun t => by simpa using Real.hasDerivAt_cos t) Real.sin_zero Real.cos_zero t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem exp_shear (t : ℝ) :
    exp (t • !![(0:ℝ), 1; 0, 0]) = !![1, t; 0, 1] := by
  have h := exp_of_sq (!![(0:ℝ), 1; 0, 0]) 0 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (fun _ => 1) (fun t => t) (fun t => hasDerivAt_id t)
    (fun t => by simpa using hasDerivAt_const t (1:ℝ)) rfl rfl t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem exp_boost (t : ℝ) :
    exp (t • !![(0:ℝ), 1; 1, 0]) = !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] := by
  have h := exp_of_sq (!![(0:ℝ), 1; 1, 0]) (-1) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    Real.cosh Real.sinh (fun t => Real.hasDerivAt_sinh t)
    (fun t => by simpa using Real.hasDerivAt_cosh t) Real.sinh_zero Real.cosh_zero t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem det_planar (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.trace = 0) (c s : ℝ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • A).det = c ^ 2 + A.det * s ^ 2 := by
  have h : A 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at hA; linarith
  simp [Matrix.det_fin_two, h]; ring

theorem det_exp_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    (exp (Matrix.diagonal d)).det = Real.exp (∑ i, d i) := by
  rw [Matrix.exp_diagonal, Matrix.det_diagonal, Real.exp_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

end TwoByTwo

section More
open Matrix
open scoped Matrix.Norms.Operator

/-- Jacobi's equation as a system: the matrix `!![0, 1; -K, 0]`. -/
theorem exp_jacobi (K : ℝ) (c s : ℝ → ℝ) (hs : ∀ t, HasDerivAt s (c t) t)
    (hc : ∀ t, HasDerivAt c (-K * s t) t) (hs0 : s 0 = 0) (hc0 : c 0 = 1) (t : ℝ) :
    exp (t • !![(0:ℝ), 1; -K, 0]) = !![c t, s t; -K * s t, c t] := by
  have h := exp_of_sq (!![(0:ℝ), 1; -K, 0]) K (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    c s hs hc hs0 hc0 t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The Heisenberg group is the exponential of the strictly upper triangular matrices. -/
theorem exp_heisenberg (a b c : ℝ) :
    exp (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]) = !![1, a, c + a * b / 2; 0, 1, b; 0, 0, 1] := by
  have hN : (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]) * !![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]
      * !![(0:ℝ), a, c; 0, 0, b; 0, 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h := exp_jordan3 (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]) hN 0 1
  simp only [zero_smul, zero_add, one_smul, mul_one, Real.exp_zero, one_pow] at h
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp
  ring

/-- The Frenet matrix of a helix satisfies `A³ = -(κ² + τ²) A`. -/
theorem frenet_cube (k τ : ℝ) :
    (!![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]) * !![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]
      * !![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]
      = (-(k ^ 2 + τ ^ 2)) • !![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring

/-- Liouville's formula for a diagonalizable matrix. -/
theorem det_exp_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : IsUnit P) (d : n → ℝ) :
    (exp (P * Matrix.diagonal d * P⁻¹)).det = Real.exp (∑ i, d i) := by
  rw [Matrix.exp_conj _ _ hP, Matrix.det_conj hP, det_exp_diagonal]

end More

section Helix
open Matrix
open scoped Matrix.Norms.Operator

/-- The Frenet frame of a helix turns by Rodrigues' formula with `ω² = κ² + τ²`. -/
theorem exp_frenet (k τ w : ℝ) (hw : w ≠ 0) (hkt : k ^ 2 + τ ^ 2 = w ^ 2) (t : ℝ) :
    exp (t • !![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]) =
      1 + (Real.sin (w * t) / w) • !![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]
        + ((1 - Real.cos (w * t)) / w ^ 2) •
          (!![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0] * !![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]) := by
  have h := exp_of_cube (!![(0:ℝ), k, 0; -k, 0, τ; 0, -τ, 0]) w hw
    (by rw [frenet_cube, hkt]) t
  exact h

end Helix

/-! ## Liouville's formula -/

section Det
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Jacobi's formula along a curve of matrices, from the derivatives of the entries. -/
theorem hasDerivAt_det (Y : ℝ → Matrix n n ℝ) (Y' : Matrix n n ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun u => Y u i j) (Y' i j) t) :
    HasDerivAt (fun u => (Y u).det)
      (∑ k, ((Y t).updateCol k (fun i => Y' i k)).det) t := by
  have h1 : ∀ σ : Equiv.Perm n, HasDerivAt (fun u => ∏ i, Y u (σ i) i)
      (∑ k, (∏ j ∈ Finset.univ.erase k, Y t (σ j) j) • Y' (σ k) k) t :=
    fun σ => HasDerivAt.fun_finsetProd (fun i _ => h (σ i) i)
  have h2 : HasDerivAt
      (fun u => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Y u (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k, (∏ j ∈ Finset.univ.erase k, Y t (σ j) j) • Y' (σ k) k) t :=
    HasDerivAt.fun_sum (fun σ _ => (h1 σ).const_mul _)
  convert h2 using 1
  · funext u; exact Matrix.det_apply' _
  · simp only [Matrix.det_apply']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Matrix.updateCol_self,
      smul_eq_mul, mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

open scoped Matrix.Norms.Operator in
/-- Liouville's formula: `det e^A = e^{tr A}` for every real square matrix. -/
theorem det_exp (A : Matrix n n ℝ) : (exp A).det = Real.exp A.trace := by
  have hE : ∀ t : ℝ, HasDerivAt (fun u : ℝ => exp (u • A)) (exp (t • A) * A) t :=
    fun t => hasDerivAt_exp_smul_const A t
  have hentry : ∀ (t : ℝ) (i j : n),
      HasDerivAt (fun u : ℝ => exp (u • A) i j) ((exp (t • A) * A) i j) t := by
    intro t i j
    let L : Matrix n n ℝ →L[ℝ] ℝ :=
      ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_id.matrix_elem i j⟩
    exact L.hasFDerivAt.comp_hasDerivAt t (hE t)
  have hf : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (exp (u • A)).det)
      (A.trace * (exp (t • A)).det) t := by
    intro t
    have h := hasDerivAt_det (fun u => exp (u • A)) (exp (t • A) * A) t (hentry t)
    have hk : ∀ k, ((exp (t • A)).updateCol k (fun i => (exp (t • A) * A) i k)).det
        = A k k * (exp (t • A)).det := by
      intro k
      have h3 := Matrix.det_updateCol_sum (exp (t • A)) k (fun l => A l k)
      simp only [smul_eq_mul] at h3
      have e : (fun i => (exp (t • A) * A) i k) = (fun r => ∑ l, A l k * exp (t • A) r l) := by
        funext i; simp [Matrix.mul_apply, mul_comm]
      rw [e]; exact h3
    convert h using 1
    simp only [hk, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
  have h := exp_unique (A.trace) (fun u => (exp (u • A)).det) hf (by simp) 1
  simpa [Real.exp_eq_exp_ℝ] using h

end Det

/-! ## The plane with trace zero, and examples from mechanics -/

section Plane
open Matrix
open scoped Matrix.Norms.Operator

/-- A real `2 × 2` matrix of trace zero with `K = det A`: `e^{tA} = c_K(t) 1 + s_K(t) A`, where
`s'' + K s = 0`. Rotation (`K > 0`), shear (`K = 0`) and boost (`K < 0`) are one formula. -/
theorem exp_planar (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.trace = 0)
    (c s : ℝ → ℝ) (hs : ∀ t, HasDerivAt s (c t) t) (hc : ∀ t, HasDerivAt c (-A.det * s t) t)
    (hs0 : s 0 = 0) (hc0 : c 0 = 1) (t : ℝ) :
    exp (t • A) = c t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s t • A :=
  exp_of_sq A A.det (sq_of_trace_zero A hA) c s hs hc hs0 hc0 t

/-- The lower shear. -/
theorem exp_shear_lower (t : ℝ) :
    exp (t • !![(0:ℝ), 0; 1, 0]) = !![1, 0; t, 1] := by
  have h := exp_of_sq (!![(0:ℝ), 0; 1, 0]) 0 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (fun _ => 1) (fun t => t) (fun t => hasDerivAt_id t)
    (fun t => by simpa using hasDerivAt_const t (1:ℝ)) rfl rfl t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A free particle: the system `x' = v`, `v' = 0` is a Jordan block, and its flow is
`x₀ + v₀ t`. -/
theorem free_particle (x0 v0 t : ℝ) :
    exp (t • !![(0:ℝ), 1; 0, 0]) *ᵥ ![x0, v0] = ![x0 + v0 * t, v0] := by
  rw [exp_shear]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Critical damping, `x'' + 2ω x' + ω² x = 0`: the matrix has the double root `-ω` and one
eigenvector, and the flow is `e^{-ωt}` times a polynomial of degree one. -/
theorem critical_damping (ω t : ℝ) :
    exp (t • !![(0:ℝ), 1; -ω ^ 2, -2 * ω]) =
      Real.exp (-ω * t) • !![1 + ω * t, t; -ω ^ 2 * t, 1 - ω * t] := by
  have h := exp_of_double_root (!![(0:ℝ), 1; -ω ^ 2, -2 * ω]) (-ω) (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring) t
  refine h.trans ?_
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Resonance: `x(t) = t sin ωt / (2ω)` has `x' = sin ωt / (2ω) + t cos ωt / 2` and
`x'' = cos ωt - ω² x`: the answer to a force at the system's own frequency grows like `t`. -/
theorem resonance_solution (ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun u : ℝ => u * Real.sin (ω * u) / (2 * ω))
      (Real.sin (ω * t) / (2 * ω) + t * Real.cos (ω * t) / 2) t ∧
    HasDerivAt (fun u : ℝ => Real.sin (ω * u) / (2 * ω) + u * Real.cos (ω * u) / 2)
      (Real.cos (ω * t) - ω ^ 2 * (t * Real.sin (ω * t) / (2 * ω))) t := by
  have hl : HasDerivAt (fun u : ℝ => ω * u) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (ω * u)) (Real.cos (ω * t) * ω) t := hl.sin
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (ω * u)) (-Real.sin (ω * t) * ω) t := hl.cos
  constructor
  · exact (((hasDerivAt_id t).mul hsin).div_const (2 * ω)).congr_deriv (by
      simp only [id]; field_simp)
  · exact ((hsin.div_const (2 * ω)).add (((hasDerivAt_id t).mul hcos).div_const 2)).congr_deriv (by
      simp only [id]; field_simp; ring)

/-- A triangular matrix with two distinct eigenvalues. -/
theorem exp_triangular_two (a b c t : ℝ) (hne : a ≠ b) :
    exp (t • !![a, c; 0, b]) =
      !![Real.exp (a * t), c * (Real.exp (a * t) - Real.exp (b * t)) / (a - b); 0, Real.exp (b * t)] := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  have h := exp_of_two_roots (!![a, c; 0, b]) a b hne (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]) t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp
  ring

/-- Growth before decay: for the stable matrix `!![-1, 10; 0, -2]` the corner entry of `e^{tA}`,
`10 (e^{-t} - e^{-2t})`, reaches `5/2` at `t = ln 2`. -/
theorem transient_peak :
    10 * (Real.exp (-1 * Real.log 2) - Real.exp (-2 * Real.log 2)) / (-1 - -2) = 5 / 2 := by
  have h1 : Real.exp (-1 * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    have e : -2 * Real.log 2 = -(Real.log 2 + Real.log 2) := by ring
    rw [e, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  rw [h1, h2]; norm_num

end Plane

/-! ## Bridges to the other files -/

section Bridges
open Matrix
open scoped Matrix.Norms.Operator

/-- **Bridge to lesson `ehg_exponential_map_curvatures`.** Jacobi's equation `J'' + K J = 0` is the system with the matrix
`!![0, 1; -K, 0]`, and the corner entry of its exponential is the Jacobi field with `J(0) = 0`,
`J'(0) = 1`: `sin t`, `t`, `sinh t` for `K = 1, 0, -1`, the three functions of `jacobi_sphere`,
`jacobi_plane` and `jacobi_hyperbolic`. -/
theorem jacobi_entry (t : ℝ) :
    (exp (t • !![(0:ℝ), 1; -1, 0]) 0 1 = Real.sin t ∧
      deriv (deriv Real.sin) t + Real.sin t = 0) ∧
    (exp (t • !![(0:ℝ), 1; 0, 0]) 0 1 = t ∧
      deriv (deriv fun u : ℝ => u) t = 0) ∧
    (exp (t • !![(0:ℝ), 1; 1, 0]) 0 1 = Real.sinh t ∧
      deriv (deriv Real.sinh) t - Real.sinh t = 0) := by
  refine ⟨⟨?_, jacobi_sphere t⟩, ⟨?_, jacobi_plane t⟩, ⟨?_, jacobi_hyperbolic t⟩⟩
  · have h := exp_jacobi 1 Real.cos Real.sin (fun t => Real.hasDerivAt_sin t)
      (fun t => by simpa using Real.hasDerivAt_cos t) Real.sin_zero Real.cos_zero t
    rw [h]; simp
  · rw [exp_shear]; simp
  · rw [exp_boost]; simp

/-- **Bridge to lesson `mirrors_transport_lie_riemann`.** Parallel transport along the parallel of the sphere at the angle `θ`
from the pole is the system `a' = cos θ · b`, `b' = -cos θ · a` of `Transport.latitude_transport`.
Its matrix is `cos θ` times the generator of rotations, and its flow is the rotation by the
angle `s cos θ`. -/
theorem latitude_exp (θ s : ℝ) :
    exp (s • !![(0:ℝ), Real.cos θ; -Real.cos θ, 0]) =
      !![Real.cos (Real.cos θ * s), Real.sin (Real.cos θ * s);
         -Real.sin (Real.cos θ * s), Real.cos (Real.cos θ * s)] := by
  have e : s • !![(0:ℝ), Real.cos θ; -Real.cos θ, 0] = (Real.cos θ * s) • !![(0:ℝ), 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have h := exp_jacobi 1 Real.cos Real.sin (fun t => Real.hasDerivAt_sin t)
    (fun t => by simpa using Real.hasDerivAt_cos t) Real.sin_zero Real.cos_zero (Real.cos θ * s)
  rw [e, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The first column of `latitude_exp` is the pair of functions whose derivatives
`Transport.latitude_transport` computes. -/
theorem latitude_exp_column (θ s : ℝ) :
    exp (s • !![(0:ℝ), Real.cos θ; -Real.cos θ, 0]) *ᵥ ![0, 1] =
      ![Real.sin (Real.cos θ * s), Real.cos (Real.cos θ * s)] ∧
    HasDerivAt (fun s => Real.sin (Real.cos θ * s)) (Real.cos θ * Real.cos (Real.cos θ * s)) s ∧
    HasDerivAt (fun s => Real.cos (Real.cos θ * s)) (-Real.cos θ * Real.sin (Real.cos θ * s)) s := by
  refine ⟨?_, Transport.latitude_transport θ s⟩
  rw [latitude_exp]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Transport along the horocycle `y = 1` of the half-plane: the system `a' = b`, `b' = -a`.
The vector turns against the frame at the rate `1`, whatever the length. -/
theorem horocycle_exp (s : ℝ) :
    exp (s • !![(0:ℝ), 1; -1, 0]) = !![Real.cos s, Real.sin s; -Real.sin s, Real.cos s] := by
  have h := latitude_exp 0 s
  simpa using h

/-- **Bridge to lessons `thurston_geometries` and `mirrors_transport_lie_riemann`.** The exponential of the infinitesimal rotation `Thurston.Lz`
is the rotation `Transport.rotZ` about the third axis. -/
theorem exp_Lz (t : ℝ) : exp (t • Thurston.Lz) = Transport.rotZ t := by
  have h := exp_of_cube Thurston.Lz 1 one_ne_zero (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Thurston.Lz, Matrix.mul_apply, Fin.sum_univ_three]) t
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Thurston.Lz, Transport.rotZ]

/-- **Bridge to lesson `thurston_geometries`.** The group Nil is the group of the exponentials of strictly upper
triangular matrices: the product of two of them is the product of `Thurston.heis_matrix`. -/
theorem heis_exp (a b c a' b' c' : ℝ) :
    exp (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]) * exp (!![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0]) =
      !![1, a + a', (c + a * b / 2) + (c' + a' * b' / 2) + a * b'; 0, 1, b + b'; 0, 0, 1] := by
  rw [exp_heisenberg, exp_heisenberg, Thurston.heis_matrix]

/-- **Bridge to lesson `thurston_geometries`.** For two shears that do not commute, `e^X e^Y` is the cat map of
`Thurston.cat_map`, and it is not `e^{X+Y}`: the law `e^{X+Y} = e^X e^Y` needs `XY = YX`. -/
theorem cat_map_exp :
    exp (!![(0:ℝ), 1; 0, 0]) * exp (!![(0:ℝ), 0; 1, 0]) = !![2, 1; 1, 1] ∧
    exp (!![(0:ℝ), 1; 0, 0] + !![(0:ℝ), 0; 1, 0]) ≠ !![2, 1; 1, 1] := by
  have hX := exp_shear 1
  have hY := exp_shear_lower 1
  rw [one_smul] at hX hY
  constructor
  · rw [hX, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · have hB := exp_boost 1
    rw [one_smul] at hB
    have e : !![(0:ℝ), 1; 0, 0] + !![(0:ℝ), 0; 1, 0] = !![(0:ℝ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e, hB]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
    have := Real.self_lt_sinh_iff.mpr (zero_lt_one)
    linarith

/-- **Bridge to lesson `hyperbolic_reflections_born_oppenheimer`.** The boost `HyperbolicQuantum.boostX` of the hyperboloid model is the
exponential of its generator. -/
theorem exp_boostX (η : ℝ) :
    exp (η • !![(0:ℝ), 1, 0; 1, 0, 0; 0, 0, 0]) = HyperbolicQuantum.boostX η := by
  have h := exp_of_cube_hyp (!![(0:ℝ), 1, 0; 1, 0, 0; 0, 0, 0]) 1 one_ne_zero (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]) η
  refine h.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [HyperbolicQuantum.boostX]

/-- **Bridge to lesson `hamiltonian_quantum_transition`.** Liouville's theorem for every linear Hamiltonian flow: the matrix `J S`
with `S` symmetric has trace zero (`Hamilton.hamiltonian_trace_zero`), so `det e^{tJS} = 1`. -/
theorem liouville_linear {l : Type*} [DecidableEq l] [Fintype l]
    (S : Matrix (l ⊕ l) (l ⊕ l) ℝ) (hS : Sᵀ = S) (t : ℝ) :
    (exp (t • (Matrix.J l ℝ * S))).det = 1 := by
  rw [det_exp, Matrix.trace_smul, Hamilton.hamiltonian_trace_zero S hS]
  simp

/-- **Bridge to lesson `normal_forms_jordan_schur`.** The matrix `NormalForms.exA` has the double root `2` with one
eigenvector and the simple root `1`; its exponential is `e^{2t}(E₂ + tN) + e^{t} E₁` with the
nilpotent part `N = NormalForms.exN`. -/
theorem example_exp (t : ℝ) :
    exp (t • NormalForms.exA) =
      Real.exp (2 * t) • (!![(1:ℝ), 0, 0; 2, -1, 1; 2, -2, 2] + t • NormalForms.exN)
        + Real.exp (1 * t) • !![(0:ℝ), 0, 0; -2, 2, -1; -2, 2, -1] := by
  refine exp_of_split NormalForms.exA _ _ NormalForms.exN 2 1 ?_ ?_ ?_ ?_ t <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [NormalForms.exA, NormalForms.exN, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.one_apply]

end Bridges

section ComplexBridges
open Matrix
open scoped Matrix.Norms.Operator

/-- **Bridge to lesson `qm_foundations`.** If `H² = 1` (a mirror, a Pauli matrix), then
`e^{-itH} = cos t - i sin t · H`. -/
theorem exp_involution {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H * H = 1) (t : ℝ) :
    exp (t • ((-Complex.I) • H)) = Real.cos t • (1 : Matrix n n ℂ) + Real.sin t • ((-Complex.I) • H) := by
  refine exp_of_sq ((-Complex.I) • H) 1 ?_ Real.cos Real.sin (fun t => Real.hasDerivAt_sin t)
    (fun t => by simpa using Real.hasDerivAt_cos t) Real.sin_zero Real.cos_zero t
  rw [smul_mul_smul_comm, hH]
  ext i j
  simp [Matrix.one_apply]

/-- **Bridge to lesson `reflections_spin_quantum_jumps`.** The matrix of the exceptional point squares to zero
(`Reflections.exceptionalPoint_sq`), so its exponential stops after two terms: `e^{tH} = 1 + tH`,
a polynomial in `t` and not an oscillation. -/
theorem exceptional_point (t : ℝ) :
    exp (t • (!![Complex.I, 1; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) =
      1 + t • (!![Complex.I, 1; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : (!![Complex.I, 1; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
      * !![Complex.I, 1; 1, -Complex.I] = 0 := by
    have h := Reflections.exceptionalPoint_sq
    rwa [sq] at h
  have h := exp_of_double_root (!![Complex.I, 1; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) 0
    (by simpa using hsq) t
  refine h.trans ?_
  simp

end ComplexBridges

/-- **Bridge to lessons `residues_contours` and `quaternions_octonions`.** Euler's formula in the quaternions: for a quaternion with
`q² = -1` (a unit imaginary one), `e^{tq} = cos t + sin t · q`. The same lemma `exp_of_sq` gives
Euler's formula in `ℂ` (`euler`) and the rotation of the plane (`exp_rotation`). -/
theorem quaternion_exp (q : Quaternion ℝ) (hq : q * q = -1) (t : ℝ) :
    exp (t • q) = Real.cos t • (1 : Quaternion ℝ) + Real.sin t • q :=
  exp_of_sq q 1 (by rw [hq]; simp) Real.cos Real.sin (fun t => Real.hasDerivAt_sin t)
    (fun t => by simpa using Real.hasDerivAt_cos t) Real.sin_zero Real.cos_zero t

/-! ## The spectrum decides the growth -/

section Growth
open Filter Topology Set

section Algebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- An eigenvector of `a` is an eigenvector of `e^a`. -/
theorem exp_mul_eigen [CompleteSpace 𝔸] {a w : 𝔸} {l : ℂ} (h : a * w = l • w) :
    exp a * w = Complex.exp l • w := by
  have hp : ∀ n : ℕ, a ^ n * w = l ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, h, smul_smul, ← pow_succ]
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right w
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) l).smul_const w
  rw [Complex.exp_eq_exp_ℂ]
  refine h1.unique ?_
  convert h2 using 2 with n
  rw [smul_mul_assoc, hp, smul_eq_mul, smul_smul]

/-- **The spectrum of `e^a`**, in a finite-dimensional algebra (matrices): each of its points is
`e^λ` with `λ` in the spectrum of `a`. -/
theorem spectrum_exp [FiniteDimensional ℂ 𝔸] (a : 𝔸) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (exp a)) : ∃ l ∈ spectrum ℂ a, μ = Complex.exp l := by
  have : CompleteSpace 𝔸 := FiniteDimensional.completeSpace ℂ 𝔸
  -- multiplication by `e^a - μ` has a kernel
  obtain ⟨x, hx0, hx⟩ : ∃ x : 𝔸, x ≠ 0 ∧ exp a * x = μ • x := by
    by_contra hcon
    push Not at hcon
    refine (spectrum.mem_iff.mp hμ) ?_
    set c : 𝔸 := algebraMap ℂ 𝔸 μ - exp a with hc
    have inj : Function.Injective (LinearMap.mulLeft ℂ c) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      refine hcon x hx0 ?_
      have h2 : c * x = 0 := hx
      rw [hc, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2
      exact (sub_eq_zero.mp h2).symm
    obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp inj 1
    have hy : c * y = 1 := hy
    have hy' : y * c = 1 := by
      apply inj
      change c * (y * c) = c * 1
      rw [← mul_assoc, hy, one_mul, mul_one]
    exact ⟨⟨c, y, hy, hy'⟩, rfl⟩
  -- its kernel is kept by `a`, so it contains an eigenvector of `a`
  let W : Submodule ℂ 𝔸 := Module.End.eigenspace (LinearMap.mulLeft ℂ (exp a)) μ
  have mem : ∀ y : 𝔸, y ∈ W ↔ exp a * y = μ • y := fun y => Module.End.mem_eigenspace_iff
  have hW : ∀ y ∈ W, LinearMap.mulLeft ℂ a y ∈ W := by
    intro y hy
    rw [mem] at hy ⊢
    change exp a * (a * y) = μ • (a * y)
    rw [← mul_assoc, ← ((Commute.refl a).exp_right).eq, mul_assoc, hy, mul_smul_comm]
  have : Nontrivial W := ⟨⟨⟨x, (mem x).mpr hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((LinearMap.mulLeft ℂ a).restrict hW)
  obtain ⟨⟨w, hwW⟩, hw⟩ := hl.exists_hasEigenvector
  have hw0 : w ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hlw : a * w = l • w := congrArg Subtype.val hw.apply_eq_smul
  refine ⟨l, ?_, ?_⟩
  · rw [spectrum.mem_iff]
    intro hu
    have : (algebraMap ℂ 𝔸 l - a) * w = 0 := by
      rw [sub_mul, hlw, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_self]
    exact hw0 ((hu.mul_right_eq_zero).mp this)
  · have h1 := (mem w).mp hwW
    rw [exp_mul_eigen hlw] at h1
    exact (smul_left_injective ℂ hw0 h1).symm

/-- **The rate of growth is read from the spectrum.** If every `λ` of the spectrum of `a` has a real part
below `ω`, then `‖e^{ta}‖ ≤ M e^{ωt}` for `t ≥ 0`. Proof: by the last theorem and Gelfand's formula the powers of
`e^a` are in the end smaller than those of `e^ω`. -/
theorem growth_bound [FiniteDimensional ℂ 𝔸] (a : 𝔸) {ω : ℝ}
    (h : ∀ l ∈ spectrum ℂ a, l.re < ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • a)‖ ≤ M * Real.exp (ω * t) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have : CompleteSpace 𝔸 := FiniteDimensional.completeSpace ℂ 𝔸
  rcases subsingleton_or_nontrivial 𝔸 with hs | hn
  · exact ⟨1, one_pos, fun t _ => by
      rw [Subsingleton.elim (exp ((t : ℂ) • a)) 0, norm_zero]; positivity⟩
  -- the spectral radius of `e^a` is less than `e^ω`
  have hr : spectralRadius ℂ (exp a) < (Real.toNNReal (Real.exp ω) : ENNReal) := by
    apply spectralRadius_lt_of_forall_mem_spectrum_lt
    intro z hz
    obtain ⟨l, hl, rfl⟩ := spectrum_exp a hz
    rw [← ofReal_norm, Complex.norm_exp, ENNReal.ofReal]
    exact_mod_cast (Real.toNNReal_lt_toNNReal_iff (Real.exp_pos ω)).mpr
      (Real.exp_lt_exp.mpr (h l hl))
  -- so the powers of `e^a` are bounded by those of `e^ω`
  have h1 : ∀ᶠ n : ℕ in atTop, ‖exp a ^ n‖ ≤ Real.exp ω ^ n := by
    have h2 := (pow_norm_pow_one_div_tendsto_nhds_spectralRadius (exp a)).eventually_lt_const hr
    filter_upwards [h2, eventually_gt_atTop 0] with n hn hn0
    have h3 : ‖exp a ^ n‖ ^ (1 / n : ℝ) < Real.exp ω := by
      rw [ENNReal.ofReal] at hn
      have := ENNReal.coe_lt_coe.mp hn
      exact (Real.toNNReal_lt_toNNReal_iff (Real.exp_pos ω)).mp this
    have h4 : ‖exp a ^ n‖ = (‖exp a ^ n‖ ^ (1 / n : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
        inv_mul_cancel₀ (by exact_mod_cast hn0.ne'), Real.rpow_one]
    rw [h4]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h3.le n
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  -- a bound for all powers
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖exp a ^ n‖ ≤ C * Real.exp ω ^ n := by
    refine ⟨1 + ∑ k ∈ Finset.range N, ‖exp a ^ k‖ / Real.exp ω ^ k, by positivity, fun n => ?_⟩
    have hs : 0 ≤ ∑ k ∈ Finset.range N, ‖exp a ^ k‖ / Real.exp ω ^ k := by positivity
    rcases lt_or_ge n N with hn | hn
    · have h5 : ‖exp a ^ n‖ / Real.exp ω ^ n ≤ ∑ k ∈ Finset.range N, ‖exp a ^ k‖ / Real.exp ω ^ k :=
        Finset.single_le_sum (f := fun k => ‖exp a ^ k‖ / Real.exp ω ^ k)
          (fun k _ => by positivity) (Finset.mem_range.mpr hn)
      rw [div_le_iff₀ (by positivity)] at h5
      nlinarith [pow_pos (Real.exp_pos ω) n]
    · have := hN n hn
      nlinarith [pow_pos (Real.exp_pos ω) n]
  -- and a bound for the part of `t` after the last whole number
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun r : ℝ => exp ((r : ℂ) • a))
    ((exp_continuous.comp (by fun_prop)).continuousOn)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨C * Real.exp |ω| * (K + 1), by positivity, fun t ht => ?_⟩
  set n := ⌊t⌋₊ with hn
  have hn1 : (n : ℝ) ≤ t := Nat.floor_le ht
  have hn2 : t < n + 1 := Nat.lt_floor_add_one t
  have hsplit : (t : ℂ) • a = n • a + ((t - n : ℝ) : ℂ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    congr 1
    push_cast
    ring
  have hcomm : Commute (n • a) (((t - n : ℝ) : ℂ) • a) :=
    ((Commute.refl a).smul_right _).smul_left _
  have h6 : ‖exp (((t - n : ℝ) : ℂ) • a)‖ ≤ K := hK (t - n) ⟨by linarith, by linarith⟩
  have h7 : Real.exp ω ^ n ≤ Real.exp |ω| * Real.exp (ω * t) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : ω * (n - t) ≤ |ω| := by
      calc ω * (n - t) ≤ |ω * (n - t)| := le_abs_self _
        _ = |ω| * |n - t| := abs_mul _ _
        _ ≤ |ω| * 1 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_le]; constructor <;> linarith
        _ = |ω| := mul_one _
    linarith
  rw [hsplit, exp_add_of_commute hcomm, exp_nsmul]
  calc ‖exp a ^ n * exp (((t - n : ℝ) : ℂ) • a)‖
      ≤ ‖exp a ^ n‖ * ‖exp (((t - n : ℝ) : ℂ) • a)‖ := norm_mul_le _ _
    _ ≤ (C * Real.exp ω ^ n) * K := by gcongr; exact hC n
    _ ≤ (C * (Real.exp |ω| * Real.exp (ω * t))) * (K + 1) := by gcongr; linarith
    _ = C * Real.exp |ω| * (K + 1) * Real.exp (ω * t) := by ring

end Algebra

open Matrix
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real parts of the eigenvalues of a matrix leave room below any larger number. -/
theorem exists_rate (A : Matrix n n ℂ) {r : ℝ}
    (h : ∀ l ∈ spectrum ℂ A, l.re < r) :
    ∃ ω < r, ∀ l ∈ spectrum ℂ A, l.re < ω := by
  have hf : (spectrum ℂ A).Finite := Matrix.finite_spectrum A
  obtain ⟨ω, h1, h2⟩ := Order.exists_between_finsets
    (hf.toFinset.image Complex.re) {r} (by simpa using h)
  exact ⟨ω, h2 r (by simp), fun l hl => h1 l.re
    (Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hl))⟩

/-- The norm of a real matrix does not change when its entries are read as
complex numbers. -/
theorem norm_map_ofReal (A : Matrix n n ℝ) : ‖A.map ((↑) : ℝ → ℂ)‖ = ‖A‖ := by
  simp [Matrix.linfty_opNorm_def]

/-- The exponential of a real matrix, read as a complex one. -/
theorem exp_map_ofReal (A : Matrix n n ℝ) (t : ℝ) :
    (exp (t • A)).map ((↑) : ℝ → ℂ) = exp ((t : ℂ) • A.map ((↑) : ℝ → ℂ)) := by
  have h1 : (t : ℂ) • A.map ((↑) : ℝ → ℂ) = (t • A).map ((↑) : ℝ → ℂ) := by
    ext i j; simp
  rw [h1]
  exact map_exp (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ)
    (by exact continuous_id.matrix_map Complex.continuous_ofReal) (t • A)

/-- An eigenvector of a matrix is an eigenvector of its exponential. -/
theorem exp_mulVec_eigen {a : Matrix n n ℂ} {z : n → ℂ} {l : ℂ}
    (h : a *ᵥ z = l • z) : exp a *ᵥ z = Complex.exp l • z := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  have h1 : a * vecMulVec z (Pi.single i₀ 1) = l • vecMulVec z (Pi.single i₀ 1) := by
    rw [mul_vecMulVec, h, smul_vecMulVec]
  have h2 := exp_mul_eigen h1
  rw [mul_vecMulVec, ← smul_vecMulVec] at h2
  ext i
  have h3 := congrFun (congrFun h2 i) i₀
  simp only [vecMulVec_apply, Pi.single_eq_same, mul_one] at h3
  exact h3

/-- **The criterion of stability**: `e^{tA} → 0` for `t → ∞` exactly when every eigenvalue of `A` has a negative
real part. -/
theorem tendsto_zero_iff (A : Matrix n n ℂ) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • A)) atTop (𝓝 0) ↔ ∀ l ∈ spectrum ℂ A, l.re < 0 := by
  constructor
  · intro h l hl
    by_contra hneg
    have hneg : 0 ≤ l.re := not_lt.mp hneg
    obtain ⟨z, hz0, hz⟩ : ∃ z : n → ℂ, z ≠ 0 ∧ A *ᵥ z = l • z := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hl
      obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hl
      refine ⟨z, hz0, ?_⟩
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hz
      exact (sub_eq_zero.mp hz).symm
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1 : Tendsto (fun t : ℝ => ‖exp ((t : ℂ) • A)‖ * ‖z‖) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h).mul_const ‖z‖
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually_lt_const hzn).and (eventually_ge_atTop 0)).exists
    have h2 : exp ((t : ℂ) • A) *ᵥ z = Complex.exp (t * l) • z :=
      exp_mulVec_eigen (by rw [Matrix.smul_mulVec, hz, smul_smul])
    have h3 : ‖Complex.exp (t * l) • z‖ ≤ ‖exp ((t : ℂ) • A)‖ * ‖z‖ := by
      rw [← h2]; exact Matrix.linfty_opNorm_mulVec _ _
    rw [norm_smul, Complex.norm_exp] at h3
    have h4 : ((t : ℂ) * l).re = t * l.re := by simp
    rw [h4] at h3
    have h5 : 1 ≤ Real.exp (t * l.re) := Real.one_le_exp (mul_nonneg ht0 hneg)
    nlinarith
  · intro h
    obtain ⟨ω, hω, h⟩ := exists_rate A h
    obtain ⟨M, hM0, hM⟩ := growth_bound A h
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hM t ht) ?_
    have h1 : Tendsto (fun t : ℝ => Real.exp (ω * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hω)
    simpa using h1.const_mul M

end Growth

end MatrixExp
