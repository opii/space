/-
The discrete Fourier transform, the FFT and sampling (lesson `discrete_fourier_fft`).

* Roots of unity: `geom_sum_root`, `sum_roots_of_unity` (Mathlib's), `orthogonality` of the
  characters of `ℤ/N` for every `N`; `dft`, its inverse `dft_inversion`, Parseval's identity
  (`parseval_bilinear`, `parseval`); Mathlib's own transform on `ZMod N` (`zmod_dft_dft`).
* The matrices of the transform for `N = 2` and `N = 4`: `F2_sq`, `F4_unitary`, `F4_sq`,
  `F4_pow_four`.
* Circulant matrices on any finite abelian group: every character is an eigenvector
  (`circulant_character`, `circulant_addChar`), circulants commute, the convolution theorem
  (`convolution_character`), the ring of atoms (`ring_eigenvalue`, `ring_eigenvalue_exp`).
* The step of the FFT for every `N`: `fft_split`, `fft_butterfly`, `dft_even_odd`, `dft_even_odd_half`;
  the count of operations `fftCost_eq`.
* Sampling: `alias_exp`, `alias_cos`, `alias_sin`, the tone of 5 kHz sampled at 8 kHz
  (`alias_5k_3k`), the samples of the interpolating function (`sinc_int`, `sinc_shift`).
* Filters: the moving average (`movavg_geometric`, `dirichlet_cos`, `dirichlet_sin`, `movavg_response_sq`,
  its zeros `movavg_zero`, `movavg_zero_cos`), the recursive filter of the first order
  (`recursive_eigen`, `recursive_response_sq`, `recursive_cutoff`, `recursive_tendsto`,
  `rc_backward_euler`), the Hann window (`hann_three_terms`, `hann_dft`).
* A product through the transform modulo 17, `N = 8`: `ntt_product`, `ntt_inverse`, `product_213_121`.
* Gauss sums for `p = 3, 5, 7` (`gauss_sum_three`, `gauss_sum_five`, `gauss_sum_seven`) and
  Mathlib's theorem for every quadratic character (`gauss_sum_sq`).
* The finite uncertainty principle: only its extremal example, `comb_uncertainty`.

Not here: the sampling theorem, Poisson's summation formula for the periodized spectrum, the
uncertainty principle of Donoho and Stark in general, the FFT as an algorithm with a proved bound.
-/
import Mathlib

open Finset

namespace DiscreteFourier

/-! ## Roots of unity and the characters of `ℤ/N` -/

section Roots

variable {K : Type*} [Field K]

/-- A root of unity other than `1`: the sum of its powers over one period is zero. -/
theorem geom_sum_root (z : K) (N : ℕ) (hN : z ^ N = 1) (h1 : z ≠ 1) :
    ∑ k ∈ range N, z ^ k = 0 := by
  rw [geom_sum_eq h1, hN, sub_self, zero_div]

/-- Mathlib's statement: the powers of a primitive `N`-th root of unity add up to zero. -/
theorem sum_roots_of_unity {ζ : K} {N : ℕ} (h : IsPrimitiveRoot ζ N) (hN : 1 < N) :
    ∑ k ∈ range N, ζ ^ k = 0 :=
  h.geom_sum_eq_zero hN

/-- Mathlib's statement: `e^{2πi/N}` is a primitive `N`-th root of unity. -/
theorem primitive_root_exp (N : ℕ) (hN : N ≠ 0) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
  Complex.isPrimitiveRoot_exp N hN

/-- Orthogonality of the characters `n ↦ ζ^{jn}` of `ℤ/N`, for every `N`. -/
theorem orthogonality {ζ : K} {N : ℕ} (h : IsPrimitiveRoot ζ N) {j k : ℕ}
    (hj : j < N) (hk : k < N) :
    ∑ n ∈ range N, ζ ^ (j * n) * ζ⁻¹ ^ (k * n) = if j = k then (N : K) else 0 := by
  have hz : ζ ≠ 0 := h.ne_zero (by omega)
  have e : ∀ n, ζ ^ (j * n) * ζ⁻¹ ^ (k * n) = (ζ ^ j * ζ⁻¹ ^ k) ^ n := by
    intro n; rw [mul_pow, ← pow_mul, ← pow_mul]
  simp_rw [e]
  split_ifs with hjk
  · subst hjk
    have : ζ ^ j * ζ⁻¹ ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    simp only [this, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · apply geom_sum_root
    · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm k, pow_mul, pow_mul, h.pow_eq_one,
        inv_pow, h.pow_eq_one]
      simp
    · intro hone
      rw [inv_pow] at hone
      exact hjk (h.pow_inj hj hk ((mul_inv_eq_one₀ (pow_ne_zero k hz)).mp hone))

/-- The discrete Fourier transform of the first `N` terms of `x`, with the primitive root `ζ`:
`X_k = ∑_{n<N} x_n ζ^{-kn}`. -/
def dft (ζ : K) (N : ℕ) (x : ℕ → K) (k : ℕ) : K := ∑ n ∈ range N, x n * ζ⁻¹ ^ (k * n)

/-- The inverse transform: `∑_k X_k ζ^{km} = N x_m`. -/
theorem dft_inversion {ζ : K} {N : ℕ} (h : IsPrimitiveRoot ζ N) (x : ℕ → K) {m : ℕ}
    (hm : m < N) : ∑ k ∈ range N, dft ζ N x k * ζ ^ (k * m) = N * x m := by
  unfold dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ n ∈ range N, ∑ k ∈ range N, x n * ζ⁻¹ ^ (k * n) * ζ ^ (k * m) =
      x n * (if m = n then (N : K) else 0) := by
    intro n hn
    rw [← orthogonality h hm (mem_range.mp hn), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm k n, mul_comm k m]; ring
  rw [Finset.sum_congr rfl key]
  simp [mul_ite, hm, mul_comm]

/-- Parseval's identity in its bilinear form: `∑_k X_k Y'_k = N ∑_n x_n y_n`, where `Y'` is the
transform of `y` with `ζ` in place of `ζ⁻¹`. -/
theorem parseval_bilinear {ζ : K} {N : ℕ} (h : IsPrimitiveRoot ζ N) (x y : ℕ → K) :
    ∑ k ∈ range N, dft ζ N x k * ∑ m ∈ range N, y m * ζ ^ (k * m) =
      N * ∑ n ∈ range N, x n * y n := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have := dft_inversion h x (mem_range.mp hm)
  calc ∑ k ∈ range N, dft ζ N x k * (y m * ζ ^ (k * m))
      = y m * ∑ k ∈ range N, dft ζ N x k * ζ ^ (k * m) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ = N * (x m * y m) := by rw [this]; ring

end Roots

/-- Parseval's identity for complex signals: `∑_k |X_k|² = N ∑_n |x_n|²`, for a primitive root
`ζ` of modulus one (its conjugate is its inverse). -/
theorem parseval {ζ : ℂ} {N : ℕ} (h : IsPrimitiveRoot ζ N)
    (hζ : (starRingEnd ℂ) ζ = ζ⁻¹) (x : ℕ → ℂ) :
    ∑ k ∈ range N, (Complex.normSq (dft ζ N x k) : ℂ) =
      N * ∑ n ∈ range N, (Complex.normSq (x n) : ℂ) := by
  have hconj : ∀ k, (starRingEnd ℂ) (dft ζ N x k) =
      ∑ m ∈ range N, (starRingEnd ℂ) (x m) * ζ ^ (k * m) := by
    intro k
    unfold dft
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul, map_pow, map_inv₀, hζ, inv_inv]
  have := parseval_bilinear h x (fun m => (starRingEnd ℂ) (x m))
  simp_rw [← Complex.mul_conj, hconj]
  exact this

/-- Mathlib's transform on `ZMod N`: applied twice it gives `N` times the reflected function. -/
theorem zmod_dft_dft {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ZMod.dft (ZMod.dft Φ) = fun j => (N : ℂ) • Φ (-j) :=
  ZMod.dft_dft Φ

/-- Mathlib's orthogonality on any finite abelian group: the sum of all characters at `a` is the
order of the group if `a = 0`, and zero otherwise. -/
theorem sum_characters {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a : G) :
    ∑ ψ : AddChar G ℂ, ψ a = if a = 0 then (Fintype.card G : ℂ) else 0 :=
  AddChar.sum_apply_eq_ite a

/-! ## The matrix of the transform for `N = 2` and `N = 4` -/

/-- The transform of two points, normalized. -/
noncomputable def F2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

/-- `F₂` is symmetric and its own inverse (so it is orthogonal). -/
theorem F2_sq : F2 * F2 = 1 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F2, Matrix.mul_apply, Fin.sum_univ_two, h] <;> norm_num

/-- The transform of four points, normalized: the entry `(k, n)` is `(-i)^{kn} / 2`. -/
noncomputable def F4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, -Complex.I / 2, -1 / 2, Complex.I / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, Complex.I / 2, -1 / 2, -Complex.I / 2]

/-- The reflection `n ↦ -n` of `ℤ/4`. -/
def P4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]

/-- `F₄` is unitary. -/
theorem F4_unitary : F4 * F4.conjTranspose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Complex.ext_iff,
      Complex.conj_ofNat] <;>
    norm_num

/-- The square of the transform is the reflection `n ↦ -n`. -/
theorem F4_sq : F4 * F4 = P4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F4, P4, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

/-- The reflection is an involution. -/
theorem P4_sq : P4 * P4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P4, Matrix.mul_apply, Fin.sum_univ_four]

/-- The fourth power of the transform is the identity. -/
theorem F4_pow_four : F4 ^ 4 = 1 := by
  have h : F4 ^ 4 = (F4 * F4) * (F4 * F4) := by noncomm_ring
  rw [h, F4_sq, P4_sq]

/-! ## Circulant matrices -/

section Circulant

variable {G K : Type*} [Fintype G] [AddCommGroup G] [CommRing K]

/-- Every character is an eigenvector of every circulant matrix: if `ψ(a + b) = ψ(a) ψ(b)`, then
`C ψ = (∑_m c_m ψ(-m)) ψ` for the matrix `C_{ij} = c_{i-j}`. -/
theorem circulant_character (c ψ : G → K)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) :
    (Matrix.circulant c).mulVec ψ = (∑ m, c m * ψ (-m)) • ψ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.subLeft i)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [sub_eq_add_neg, hψ]; ring

/-- The same for a character in Mathlib's sense. -/
theorem circulant_addChar (c : G → K) (ψ : AddChar G K) :
    (Matrix.circulant c).mulVec ψ = (∑ m, c m * ψ (-m)) • (ψ : G → K) :=
  circulant_character c ψ (fun a b => AddChar.map_add_eq_mul ψ a b)

/-- Mathlib's statement: two circulant matrices commute. -/
theorem circulant_commute (v w : G → K) :
    Matrix.circulant v * Matrix.circulant w = Matrix.circulant w * Matrix.circulant v :=
  Matrix.circulant_mul_comm v w

/-- Mathlib's statement: the product of two circulants is the circulant of the cyclic convolution. -/
theorem circulant_convolution (v w : G → K) :
    Matrix.circulant v * Matrix.circulant w =
      Matrix.circulant ((Matrix.circulant v).mulVec w) :=
  Matrix.circulant_mul v w

/-- The convolution theorem: a character turns the cyclic convolution into a product. -/
theorem convolution_character (v w ψ : G → K) (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) :
    ∑ i, (∑ j, v (i - j) * w j) * ψ i = (∑ i, v i * ψ i) * ∑ j, w j * ψ j := by
  have key : ∀ j, ∑ i, v (i - j) * w j * ψ i = (∑ i, v i * ψ i) * (w j * ψ j) := by
    intro j
    rw [← Equiv.sum_comp (Equiv.addRight j), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hψ]
    ring
  calc ∑ i, (∑ j, v (i - j) * w j) * ψ i = ∑ j, ∑ i, v (i - j) * w j * ψ i := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ j, (∑ i, v i * ψ i) * (w j * ψ j) := Finset.sum_congr rfl (fun j _ => key j)
    _ = _ := by rw [← Finset.mul_sum]

end Circulant

/-- The eigenvalue of the ring of atoms, `2 - 2cos θ = 4 sin²(θ/2)`. -/
theorem ring_eigenvalue (θ : ℝ) : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  rw [h]; linarith

/-- The same eigenvalue as the symbol of the second difference: `2 - z - z⁻¹` at `z = e^{iθ}`. -/
theorem ring_eigenvalue_exp (θ : ℂ) :
    2 - Complex.exp (θ * Complex.I) - Complex.exp (-θ * Complex.I) = 2 - 2 * Complex.cos θ := by
  rw [Complex.cos]; ring

/-! ## The step of the fast transform -/

section FFT

variable {R : Type*} [CommRing R]

/-- The even and the odd terms: a polynomial of `2M` terms at `w` is two polynomials of `M`
terms at `w²`. -/
theorem fft_split (x : ℕ → R) (w : R) (M : ℕ) :
    ∑ n ∈ range (2 * M), x n * w ^ n =
      ∑ m ∈ range M, x (2 * m) * (w ^ 2) ^ m
        + w * ∑ m ∈ range M, x (2 * m + 1) * (w ^ 2) ^ m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- The butterfly: at `-w` the same two sums are combined with the other sign. -/
theorem fft_butterfly (x : ℕ → R) (w : R) (M : ℕ) :
    ∑ n ∈ range (2 * M), x n * (-w) ^ n =
      ∑ m ∈ range M, x (2 * m) * (w ^ 2) ^ m - w * ∑ m ∈ range M, x (2 * m + 1) * (w ^ 2) ^ m := by
  have h := fft_split x (-w) M
  rw [neg_sq] at h
  rw [h]; ring

end FFT

section FFTField

variable {K : Type*} [Field K]

/-- The transform of `2M` points from two transforms of `M` points, first half of the output:
`X_k = E_k + ζ^{-k} O_k`. -/
theorem dft_even_odd (ζ : K) (x : ℕ → K) (M k : ℕ) :
    dft ζ (2 * M) x k =
      dft (ζ ^ 2) M (fun m => x (2 * m)) k + ζ⁻¹ ^ k * dft (ζ ^ 2) M (fun m => x (2 * m + 1)) k := by
  unfold dft
  have h := fft_split x (ζ⁻¹ ^ k) M
  have e1 : ∀ n, ζ⁻¹ ^ (k * n) = (ζ⁻¹ ^ k) ^ n := fun n => pow_mul _ _ _
  have e2 : ∀ m, (ζ ^ 2)⁻¹ ^ (k * m) = ((ζ⁻¹ ^ k) ^ 2) ^ m := by
    intro m
    rw [← inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  simp_rw [e1, e2]
  exact h

/-- Second half of the output: `X_{k+M} = E_k - ζ^{-k} O_k`, when `ζ^M = -1`. -/
theorem dft_even_odd_half {M : ℕ} (ζ : K) (hζ : ζ ^ M = -1) (x : ℕ → K) (k : ℕ) :
    dft ζ (2 * M) x (k + M) =
      dft (ζ ^ 2) M (fun m => x (2 * m)) k - ζ⁻¹ ^ k * dft (ζ ^ 2) M (fun m => x (2 * m + 1)) k := by
  unfold dft
  have hw : ζ⁻¹ ^ (k + M) = -(ζ⁻¹ ^ k) := by
    rw [pow_add, inv_pow ζ M, hζ]; ring
  have h := fft_butterfly x (ζ⁻¹ ^ k) M
  have e1 : ∀ n, ζ⁻¹ ^ ((k + M) * n) = (-(ζ⁻¹ ^ k)) ^ n := fun n => by rw [pow_mul, hw]
  have e2 : ∀ m, (ζ ^ 2)⁻¹ ^ (k * m) = ((ζ⁻¹ ^ k) ^ 2) ^ m := by
    intro m
    rw [← inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  simp_rw [e1, e2]
  exact h

end FFTField

/-- The number of multiplications and additions of the recursion for `N = 2^m` points:
two problems of half the size and `N` operations to combine them. -/
def fftCost : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * fftCost m + 2 ^ (m + 1)

/-- The recursion solved: `N log₂ N` for `N = 2^m`. -/
theorem fftCost_eq (m : ℕ) : fftCost m = m * 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fftCost, ih]; ring

/-- The numbers of the lesson: 24 against 64 for eight points, 10 240 against 1 048 576 for 1024. -/
theorem fft_numbers : fftCost 3 = 24 ∧ 8 ^ 2 = 64 ∧ fftCost 10 = 10240 ∧ 1024 ^ 2 = 1048576 := by
  simp [fftCost_eq]

/-! ## Sampling and aliasing -/

/-- Aliasing: at whole times `n`, the frequencies `ν` and `ν + m` give the same samples. -/
theorem alias_exp (ν : ℝ) (m n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((ν + m) * n)) =
      Complex.exp (2 * Real.pi * Complex.I * (ν * n)) := by
  have e : 2 * Real.pi * Complex.I * ((ν + m) * n) =
      2 * Real.pi * Complex.I * (ν * n) + ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For a real tone the frequency `1 - ν` gives the same cosine samples as `ν` (frequencies in
units of the sampling rate). -/
theorem alias_cos (ν : ℝ) (n : ℤ) :
    Real.cos (2 * Real.pi * ((1 - ν) * n)) = Real.cos (2 * Real.pi * (ν * n)) := by
  rw [show 2 * Real.pi * ((1 - ν) * n) = n * (2 * Real.pi) - 2 * Real.pi * (ν * n) by ring]
  exact Real.cos_int_mul_two_pi_sub _ n

/-- The sine samples change their sign. -/
theorem alias_sin (ν : ℝ) (n : ℤ) :
    Real.sin (2 * Real.pi * ((1 - ν) * n)) = -Real.sin (2 * Real.pi * (ν * n)) := by
  rw [show 2 * Real.pi * ((1 - ν) * n) = n * (2 * Real.pi) - 2 * Real.pi * (ν * n) by ring]
  exact Real.sin_int_mul_two_pi_sub _ n

/-- A tone of 5 kHz sampled 8000 times a second has the samples of a tone of 3 kHz. -/
theorem alias_5k_3k (n : ℤ) :
    Real.cos (2 * Real.pi * 5000 * (n / 8000)) = Real.cos (2 * Real.pi * 3000 * (n / 8000)) := by
  have h := alias_cos (3000 / 8000) n
  rw [show 2 * Real.pi * 5000 * ((n : ℝ) / 8000) = 2 * Real.pi * ((1 - 3000 / 8000) * n) by ring,
    show 2 * Real.pi * 3000 * ((n : ℝ) / 8000) = 2 * Real.pi * (3000 / 8000 * n) by ring]
  exact h

/-- The arithmetic of the examples: the mirror of 5 kHz in the half rate 4 kHz; a wheel of 22 turns
a second filmed at 24 frames; the rate of the compact disc and its half. -/
theorem alias_numbers :
    (8000 : ℚ) - 5000 = 3000 ∧ (8000 : ℚ) / 2 < 5000 ∧ (3000 : ℚ) < 8000 / 2 ∧
      (22 : ℤ) - 24 = -2 ∧ (44100 : ℚ) / 2 = 22050 ∧ (2 : ℚ) * 20000 < 44100 ∧
      (44100 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 := by
  norm_num

/-- The interpolating function `sin(πt)/(πt)` vanishes at every whole `t` except `0`. -/
theorem sinc_int (n : ℤ) (hn : n ≠ 0) : Real.sinc (Real.pi * n) = 0 := by
  have h : Real.pi * (n : ℝ) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [Real.sinc_of_ne_zero h, mul_comm, Real.sin_int_mul_pi, zero_div]

/-- So the series of the sampling theorem takes the right value at every sample: the `n`-th
function is `1` at `n` and `0` at the other whole points. -/
theorem sinc_shift (m n : ℤ) :
    Real.sinc (Real.pi * ((m : ℝ) - n)) = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have := sinc_int (m - n) (sub_ne_zero.mpr h)
    push_cast at this
    exact this

/-! ## The moving average -/

/-- The response of the average of `M` samples to `zⁿ`, summed as a geometric series. -/
theorem movavg_geometric (z : ℂ) (M : ℕ) (hz : z ≠ 1) :
    (∑ k ∈ range M, z⁻¹ ^ k) / M = (1 - z⁻¹ ^ M) / (M * (1 - z⁻¹)) := by
  have h1 : z⁻¹ ≠ 1 := by simpa using hz
  have h2 : (1 : ℂ) - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h3 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [geom_sum_eq h1]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0; simp
  · have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_div, div_eq_div_iff (mul_ne_zero h3 hM) (mul_ne_zero hM h2)]
    ring

/-- The zeros: a root of unity `z ≠ 1` of order dividing `M` is removed by the average. -/
theorem movavg_zero (z : ℂ) (M : ℕ) (hM : z ^ M = 1) (hz : z ≠ 1) :
    (∑ k ∈ range M, z⁻¹ ^ k) / M = 0 := by
  rw [geom_sum_root z⁻¹ M (by rw [inv_pow, hM, inv_one]) (by simpa using hz), zero_div]

/-- Dirichlet's sum of cosines: `2 sin(ω/2) ∑_{k<M} cos kω = sin((M - 1/2)ω) + sin(ω/2)`. -/
theorem dirichlet_cos (ω : ℝ) (M : ℕ) :
    2 * Real.sin (ω / 2) * ∑ k ∈ range M, Real.cos (k * ω) =
      Real.sin ((M - 1 / 2) * ω) + Real.sin (ω / 2) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero]
    rw [show ((0 : ℝ) - 1 / 2) * ω = -(ω / 2) by ring, Real.sin_neg]; ring
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [show ((M : ℝ) + 1 - 1 / 2) * ω = M * ω + ω / 2 by ring,
      show ((M : ℝ) - 1 / 2) * ω = M * ω - ω / 2 by ring, Real.sin_add, Real.sin_sub]
    ring

/-- Dirichlet's sum of sines: `2 sin(ω/2) ∑_{k<M} sin kω = cos(ω/2) - cos((M - 1/2)ω)`. -/
theorem dirichlet_sin (ω : ℝ) (M : ℕ) :
    2 * Real.sin (ω / 2) * ∑ k ∈ range M, Real.sin (k * ω) =
      Real.cos (ω / 2) - Real.cos ((M - 1 / 2) * ω) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero]
    rw [show ((0 : ℝ) - 1 / 2) * ω = -(ω / 2) by ring, Real.cos_neg]; ring
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [show ((M : ℝ) + 1 - 1 / 2) * ω = M * ω + ω / 2 by ring,
      show ((M : ℝ) - 1 / 2) * ω = M * ω - ω / 2 by ring, Real.cos_add, Real.cos_sub]
    ring

/-- The size of the response of the moving average, without a division:
`sin²(ω/2) · |∑_{k<M} e^{-ikω}|² = sin²(Mω/2)`, so `|H(ω)| = |sin(Mω/2)| / (M |sin(ω/2)|)`. -/
theorem movavg_response_sq (ω : ℝ) (M : ℕ) :
    Real.sin (ω / 2) ^ 2 *
        ((∑ k ∈ range M, Real.cos (k * ω)) ^ 2 + (∑ k ∈ range M, Real.sin (k * ω)) ^ 2) =
      Real.sin (M * ω / 2) ^ 2 := by
  have hc := dirichlet_cos ω M
  have hs := dirichlet_sin ω M
  set C := ∑ k ∈ range M, Real.cos (k * ω)
  set S := ∑ k ∈ range M, Real.sin (k * ω)
  set a := ((M : ℝ) - 1 / 2) * ω
  set b := ω / 2
  have hab : (M : ℝ) * ω = a + b := by simp only [a, b]; ring
  have h1 : Real.cos (M * ω) = 1 - 2 * Real.sin (M * ω / 2) ^ 2 := by
    have h := Real.cos_two_mul (M * ω / 2)
    have h2 := Real.sin_sq_add_cos_sq (M * ω / 2)
    rw [show 2 * (M * ω / 2) = M * ω by ring] at h
    rw [h]; linarith
  have h3 : Real.cos (M * ω) = Real.cos a * Real.cos b - Real.sin a * Real.sin b := by
    rw [hab, Real.cos_add]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  have e : 4 * (Real.sin b ^ 2 * (C ^ 2 + S ^ 2)) =
      (Real.sin a + Real.sin b) ^ 2 + (Real.cos b - Real.cos a) ^ 2 := by
    rw [← hc, ← hs]; ring
  nlinarith [e, h1, h3, ha, hb]

/-- The average over one whole period of a tone is zero: for `M ≥ 2`,
`∑_{k<M} cos(2πk/M) = 0`. -/
theorem movavg_zero_cos (M : ℕ) (hM : 2 ≤ M) :
    ∑ k ∈ range M, Real.cos (k * (2 * Real.pi / M)) = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := dirichlet_cos (2 * Real.pi / M) M
  have e1 : ((M : ℝ) - 1 / 2) * (2 * Real.pi / M) = 2 * Real.pi - Real.pi / M := by
    field_simp
  have e2 : 2 * Real.pi / M / 2 = Real.pi / M := by ring
  rw [e1, e2, Real.sin_two_pi_sub, neg_add_cancel] at h
  have hpos : 0 < Real.sin (Real.pi / M) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith [Real.pi_pos]
  rcases mul_eq_zero.mp h with h' | h'
  · linarith [mul_eq_zero.mp h' |>.resolve_left (by norm_num)]
  · exact h'

/-- The numbers of the hum: at 1000 samples a second the average of 20 samples spans one period of
50 Hz; at 8000 samples a second it takes 160. -/
theorem hum_numbers : (1000 : ℚ) / 20 = 50 ∧ (8000 : ℚ) / 160 = 50 ∧ (8000 : ℚ) / 8 = 1000 := by
  norm_num

/-! ## The recursive filter of the first order -/

/-- The power `zⁿ` passes through `y_n = a y_{n-1} + (1 - a) x_n` multiplied by
`H(z) = (1 - a) z / (z - a)`. -/
theorem recursive_eigen (a z : ℂ) (hza : z ≠ a) (n : ℕ) :
    (1 - a) * z / (z - a) * z ^ (n + 1) =
      a * ((1 - a) * z / (z - a) * z ^ n) + (1 - a) * z ^ (n + 1) := by
  have h : z - a ≠ 0 := sub_ne_zero.mpr hza
  field_simp
  ring

/-- A constant passes unchanged: `H(1) = 1`. -/
theorem recursive_dc (a : ℂ) (ha : a ≠ 1) : (1 - a) * 1 / (1 - a) = 1 := by
  have h : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  field_simp

/-- The denominator of `|H|²` on the unit circle: `|1 - a e^{-iω}|² = 1 - 2a cos ω + a²`. -/
theorem recursive_response_sq (a ω : ℝ) :
    Complex.normSq (1 - a * Complex.exp (-(ω * Complex.I))) = 1 - 2 * a * Real.cos ω + a ^ 2 := by
  have h : Complex.exp (-(ω * Complex.I)) = Real.cos ω - Real.sin ω * Complex.I := by
    rw [show -((ω : ℂ) * Complex.I) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq ω

/-- The cut-off frequency, where the power is halved: `(1 - a)² / (1 - 2a cos ω + a²) = 1/2`
exactly when `cos ω = 1 - (1 - a)² / (2a)`. -/
theorem recursive_cutoff (a c : ℝ) (ha : 0 < a) (hden : 1 - 2 * a * c + a ^ 2 ≠ 0) :
    (1 - a) ^ 2 / (1 - 2 * a * c + a ^ 2) = 1 / 2 ↔ c = 1 - (1 - a) ^ 2 / (2 * a) := by
  have ha' : a ≠ 0 := ne_of_gt ha
  rw [div_eq_iff hden]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- The pole `a` inside the unit circle: the answer to one unit sample, `(1 - a) aⁿ`, dies out. -/
theorem recursive_tendsto (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) :
    Filter.Tendsto (fun n : ℕ => (1 - a) * a ^ n) Filter.atTop (nhds 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (1 - a)
  simpa using this

/-- The same filter is the capacitor `τ y' = x - y` after Euler's backward step `h`:
`a = τ / (τ + h)`. -/
theorem rc_backward_euler (τ h x y yprev : ℝ) (hτ : 0 < τ) (hh : 0 < h) :
    τ * ((y - yprev) / h) = x - y ↔ y = τ / (τ + h) * yprev + (1 - τ / (τ + h)) * x := by
  have h1 : τ + h ≠ 0 := by positivity
  have h2 : h ≠ 0 := ne_of_gt hh
  constructor
  · intro e
    field_simp at e ⊢
    linarith
  · intro e
    rw [e]
    field_simp
    ring

/-! ## The Hann window -/

/-- The Hann window is three exponentials: `(1 - cos θ)/2 = 1/2 - e^{iθ}/4 - e^{-iθ}/4`. -/
theorem hann_three_terms (θ : ℂ) :
    (1 - Complex.cos θ) / 2 =
      1 / 2 - Complex.exp (θ * Complex.I) / 4 - Complex.exp (-θ * Complex.I) / 4 := by
  rw [Complex.cos]; ring

/-- So a windowed tone that sits on a bin fills three bins, with the weights `-1/4, 1/2, -1/4`:
with `u = e^{iθ}`, the window times `u^k` is `u^k/2 - u^{k+1}/4 - u^{k-1}/4`. -/
theorem hann_dft (u : ℂ) (hu : u ≠ 0) (k : ℕ) :
    (1 / 2 - u / 4 - u⁻¹ / 4) * u ^ (k + 1) = u ^ (k + 1) / 2 - u ^ (k + 2) / 4 - u ^ k / 4 := by
  field_simp
  ring

/-! ## A product through the transform, modulo 17 -/

/-- The transform of eight points over `ℤ/17` with the root `w` (the number `2` has order eight
modulo 17, since `2⁴ = 16 = -1`). -/
def ntt (w : ZMod 17) (x : Fin 8 → ZMod 17) (k : Fin 8) : ZMod 17 :=
  ∑ n : Fin 8, x n * w ^ (k.val * n.val)

/-- `2` is a primitive eighth root of unity modulo 17. -/
theorem two_order_eight : (2 : ZMod 17) ^ 8 = 1 ∧ (2 : ZMod 17) ^ 4 = -1 ∧ (2 : ZMod 17) * 9 = 1 ∧
    (8 : ZMod 17) * 15 = 1 := by decide

/-- The digits of 213 and of 121, lowest first. -/
def digits213 : Fin 8 → ZMod 17 := ![3, 1, 2, 0, 0, 0, 0, 0]
def digits121 : Fin 8 → ZMod 17 := ![1, 2, 1, 0, 0, 0, 0, 0]

/-- The two transforms. -/
theorem ntt_213 : ntt 2 digits213 = ![6, 13, 5, 3, 4, 9, 14, 4] := by decide
theorem ntt_121 : ntt 2 digits121 = ![4, 9, 8, 13, 0, 1, 9, 15] := by decide

/-- The product of the values, transformed back with `2⁻¹ = 9` and divided by `8` (times `15`),
gives the coefficients `3, 7, 7, 5, 2` of the product. -/
theorem ntt_product :
    (fun k => 15 * ntt 9 (fun j => ntt 2 digits213 j * ntt 2 digits121 j) k) =
      ![3, 7, 7, 5, 2, 0, 0, 0] := by decide

/-- The inverse transform undoes the transform. -/
theorem ntt_inverse : (fun k => 15 * ntt 9 (ntt 2 digits213) k) = digits213 := by decide

/-- Read as digits: `213 · 121 = 25 773`. -/
theorem product_213_121 :
    213 * 121 = 25773 ∧ 3 + 7 * 10 + 7 * 10 ^ 2 + 5 * 10 ^ 3 + 2 * 10 ^ 4 = 25773 := by
  norm_num

/-! ## Gauss sums -/

/-- `p = 3`: with `1 + ζ + ζ² = 0`, the sum `ζ - ζ²` has the square `-3`. -/
theorem gauss_sum_three {K : Type*} [Field K] (ζ : K) (h : 1 + ζ + ζ ^ 2 = 0) :
    (ζ - ζ ^ 2) ^ 2 = -3 := by
  linear_combination (ζ ^ 2 - 3 * ζ + 3) * h

/-- `p = 5`: the squares modulo 5 are `1, 4`; with `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`, the sum
`ζ - ζ² - ζ³ + ζ⁴` has the square `5`. -/
theorem gauss_sum_five {K : Type*} [Field K] (ζ : K) (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4) ^ 2 = 5 := by
  linear_combination (ζ ^ 4 - 3 * ζ ^ 3 + ζ ^ 2 + 5 * ζ - 5) * h

/-- `p = 7`: the squares modulo 7 are `1, 2, 4`; the sum has the square `-7`. -/
theorem gauss_sum_seven {K : Type*} [Field K] (ζ : K)
    (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0) :
    (ζ + ζ ^ 2 - ζ ^ 3 + ζ ^ 4 - ζ ^ 5 - ζ ^ 6) ^ 2 = -7 := by
  linear_combination (ζ ^ 6 + ζ ^ 5 - 3 * ζ ^ 4 + ζ ^ 3 + ζ ^ 2 - 7 * ζ + 7) * h

/-- The sum of `ζ^{n²}` over the classes modulo 5 is the same Gauss sum. -/
theorem quadratic_gauss_five {K : Type*} [Field K] (ζ : K)
    (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    ζ ^ (0 ^ 2) + ζ ^ (1 ^ 2) + ζ ^ (2 ^ 2) + ζ ^ (3 ^ 2) + ζ ^ (4 ^ 2) =
      ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4 := by
  norm_num
  linear_combination (ζ ^ 12 - ζ ^ 11 + ζ ^ 7 - ζ ^ 6 + ζ ^ 5 - ζ ^ 4 + ζ ^ 2 - ζ + 1) * h

/-- Mathlib's theorem for every finite field: the square of the Gauss sum of a quadratic
character `χ` and a primitive additive character `ψ` is `χ(-1)` times the number of elements. -/
theorem gauss_sum_sq {R R' : Type*} [Field R] [Fintype R] [CommRing R']
    [IsDomain R'] {χ : MulChar R R'} (hχ₁ : χ ≠ 1) (hχ₂ : χ.IsQuadratic) {ψ : AddChar R R'}
    (hψ : ψ.IsPrimitive) : gaussSum χ ψ ^ 2 = χ (-1) * Fintype.card R :=
  _root_.gaussSum_sq hχ₁ hχ₂ hψ

/-! ## The finite uncertainty principle: the extremal example -/

/-- The comb `(1, 0, 1, 0)` on `ℤ/4` and its transform `(2, 0, 2, 0)`: two points times two
points is `N = 4`, the case of equality (the normalized transform fixes the comb) in `|supp f| · |supp f̂| ≥ N`. -/
theorem comb_uncertainty :
    F4.mulVec (![1, 0, 1, 0] : Fin 4 → ℂ) = ![1, 0, 1, 0] := by
  ext i
  fin_cases i <;> simp [F4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

end DiscreteFourier
