/-
Lorentzian geometry in numbers (lesson `lorentzian_geometry`): the Minkowski plane `ℝ^{1,1}` with the form
`⟨u, v⟩ = u₀ v₀ - u₁ v₁`, computed.

* The form and the three kinds of vectors; the light cone `u₀ = ± u₁`.
* The inequalities turn around: `cauchy_schwarz_reversed` (an identity in `1 + 1`, an inequality
  for timelike vectors in `1 + 3`), `triangle_reversed`, the twin paradox `twin_paradox`.
* Boosts: `boost_form`, `boost_mul` (rapidities add), `tanh_add` (velocities do not), `gamma`,
  time dilation and length contraction, `boost_eq_exp` (bridge to `MatrixExp.exp_boost`).
* Mirrors: `mirror_mul`, two mirrors make a boost (Reference Point `two-mirrors` in the Minkowski plane).
* Signature: `det_eta`, `indefinite`, Sylvester's law of inertia (Mathlib's) and the signature
  `(1, 3)` of the weights `(1, -1, -1, -1)`.
* Quadrics: the hyperbola `t² - x² = 1` has spacelike tangents (the hyperbolic line), the
  hyperbola `x² - t² = 1` (de Sitter, `1 + 1`) has timelike ones; the uniformly accelerated
  worldline and its proper time.
* Null coordinates: `⟨u, u⟩ = (u₀ - u₁)(u₀ + u₁)`, and a boost multiplies them by `e^{∓η}`
  (Doppler's factor; `2` and `1/2` at the velocity `3/5`).
* Numbers of lesson `lorentzian_geometry`: `rapidity_angle`, `twin_angle`, `three_legs`, `signal_meets` (the horizon
  of the accelerated observer), and the reversed triangle inequality in `1 + 3` dimensions,
  `triangle_reversed4`.
* Every dimension: the two inequalities with their cases of equality on `ℝ × V`, where `V` is any
  real inner product space (`cauchy_schwarz_any`, `product_any`, `triangle_any`), the hyperbolic
  angle, polygons, and the longest path for every curve, corners allowed (`longest`,
  `longest_only`, `along_segment`); there is no shortest one (`no_shortest`).

The sign convention here is `(+, -)`: timelike vectors have `⟨u, u⟩ > 0`. The earlier files use
`HyperbolicQuantum.mink` with `(-, +, +)`; `form_eq_neg_mink` is the dictionary.
-/
import Mathlib
import SpaceLean.MatrixExp
import SpaceLean.HyperbolicQuantum

open Real Matrix

namespace Lorentz

/-! ## The form, the three kinds of vectors and the light cone -/

/-- The Minkowski form of the plane `ℝ^{1,1}`: `⟨u, v⟩ = u₀ v₀ - u₁ v₁` (time first). -/
def form (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1

/-- A timelike vector: `⟨u, u⟩ > 0`. -/
def Timelike (u : Fin 2 → ℝ) : Prop := 0 < form u u

/-- A null (lightlike) vector: `⟨u, u⟩ = 0`. -/
def Null (u : Fin 2 → ℝ) : Prop := form u u = 0

/-- A spacelike vector: `⟨u, u⟩ < 0`. -/
def Spacelike (u : Fin 2 → ℝ) : Prop := form u u < 0

/-- A future-directed timelike vector: timelike with `u₀ > 0`. -/
def Future (u : Fin 2 → ℝ) : Prop := Timelike u ∧ 0 < u 0

/-- The proper time of a vector: `τ(u) = √⟨u, u⟩`. -/
noncomputable def tau (u : Fin 2 → ℝ) : ℝ := √(form u u)

/-- The form is symmetric. -/
theorem form_comm (u v : Fin 2 → ℝ) : form u v = form v u := by
  simp only [form]; ring

/-- The form is additive in the first argument. -/
theorem form_add_left (u v w : Fin 2 → ℝ) : form (u + v) w = form u w + form v w := by
  simp only [form, Pi.add_apply]; ring

/-- Every vector is of exactly one kind: timelike, null or spacelike. -/
theorem trichotomy (u : Fin 2 → ℝ) : Timelike u ∨ Null u ∨ Spacelike u := by
  unfold Timelike Null Spacelike
  rcases lt_trichotomy (form u u) 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

/-- The light cone is the pair of lines `u₀ = u₁` and `u₀ = -u₁`. -/
theorem null_iff (u : Fin 2 → ℝ) : Null u ↔ u 0 = u 1 ∨ u 0 = -u 1 := by
  unfold Null form
  constructor
  · intro h
    have h' : (u 0 - u 1) * (u 0 + u 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> ring

/-- A vector is timelike exactly when its time component beats its space component. -/
theorem timelike_iff (u : Fin 2 → ℝ) : Timelike u ↔ |u 1| < |u 0| := by
  unfold Timelike form
  rw [← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

/-! ## The inequalities turn around -/

/-- Cauchy–Schwarz in the Minkowski plane is an identity: the excess of `⟨u, v⟩²` over
`⟨u, u⟩⟨v, v⟩` is the square of the determinant of the two vectors. -/
theorem cauchy_schwarz_identity (u v : Fin 2 → ℝ) :
    form u v ^ 2 - form u u * form v v = (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  simp only [form]; ring

/-- The reversed Cauchy–Schwarz inequality, `⟨u, u⟩⟨v, v⟩ ≤ ⟨u, v⟩²`; in `1 + 1` dimensions it
holds for all vectors. -/
theorem cauchy_schwarz_reversed (u v : Fin 2 → ℝ) : form u u * form v v ≤ form u v ^ 2 := by
  have h := cauchy_schwarz_identity u v
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

/-- Equality in the reversed Cauchy–Schwarz inequality: exactly for parallel vectors. -/
theorem cauchy_schwarz_eq_iff (u v : Fin 2 → ℝ) :
    form u v ^ 2 = form u u * form v v ↔ u 0 * v 1 = u 1 * v 0 := by
  have h := cauchy_schwarz_identity u v
  constructor
  · intro he
    have : (u 0 * v 1 - u 1 * v 0) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · intro he
    have : u 0 * v 1 - u 1 * v 0 = 0 := by linarith
    rw [this] at h
    linarith

/-- The Minkowski form of `ℝ^{1,3}`: `⟨u, v⟩ = u₀ v₀ - u₁ v₁ - u₂ v₂ - u₃ v₃`. -/
def form4 (u v : Fin 4 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- The reversed Cauchy–Schwarz inequality in `1 + 3` dimensions, for two timelike vectors. The
method: the vector `v₀ u - u₀ v` has no time component, so it is spacelike or zero. -/
theorem cauchy_schwarz_reversed4 (u v : Fin 4 → ℝ) (hu : 0 < form4 u u)
    (hv : 0 < form4 v v) :
    form4 u u * form4 v v ≤ form4 u v ^ 2 := by
  set A := form4 u u with hA
  set B := form4 v v with hB
  set P := form4 u v with hP
  have key : v 0 ^ 2 * A + u 0 ^ 2 * B ≤ 2 * (u 0 * v 0) * P := by
    simp only [hA, hB, hP, form4]
    nlinarith [sq_nonneg (v 0 * u 1 - u 0 * v 1), sq_nonneg (v 0 * u 2 - u 0 * v 2),
      sq_nonneg (v 0 * u 3 - u 0 * v 3)]
  have hu0 : 0 < u 0 ^ 2 := by
    simp only [hA, form4] at hu
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have hv0 : 0 < v 0 ^ 2 := by
    simp only [hB, form4] at hv
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hL : 0 ≤ v 0 ^ 2 * A + u 0 ^ 2 * B := by positivity
  have h1 : (v 0 ^ 2 * A + u 0 ^ 2 * B) ^ 2 ≤ (2 * (u 0 * v 0) * P) ^ 2 :=
    pow_le_pow_left₀ hL key 2
  have h2 : 4 * (u 0 ^ 2 * v 0 ^ 2) * (A * B) ≤ (v 0 ^ 2 * A + u 0 ^ 2 * B) ^ 2 := by
    nlinarith [sq_nonneg (v 0 ^ 2 * A - u 0 ^ 2 * B)]
  have h3 : 0 ≤ (u 0 ^ 2 * v 0 ^ 2) * (P ^ 2 - A * B) := by nlinarith
  have h4 : 0 < u 0 ^ 2 * v 0 ^ 2 := by positivity
  have h5 : 0 ≤ P ^ 2 - A * B := nonneg_of_mul_nonneg_right h3 h4
  linarith

/-- Two future-directed timelike vectors have a positive product. -/
theorem form_pos_of_future {u v : Fin 2 → ℝ} (hu : Future u) (hv : Future v) : 0 < form u v := by
  obtain ⟨hu, hu0⟩ := hu
  obtain ⟨hv, hv0⟩ := hv
  rw [timelike_iff, abs_of_pos hu0] at hu
  rw [timelike_iff, abs_of_pos hv0] at hv
  have h : |u 1 * v 1| < u 0 * v 0 := by
    rw [abs_mul]
    exact mul_lt_mul'' hu hv (abs_nonneg _) (abs_nonneg _)
  have := le_abs_self (u 1 * v 1)
  simp only [form]; linarith

/-- The sum of two future-directed timelike vectors is future-directed timelike. -/
theorem future_add {u v : Fin 2 → ℝ} (hu : Future u) (hv : Future v) : Future (u + v) := by
  have hp := form_pos_of_future hu hv
  refine ⟨?_, ?_⟩
  · unfold Timelike
    have hu' : 0 < form u u := hu.1
    have hv' : 0 < form v v := hv.1
    have : form (u + v) (u + v) = form u u + 2 * form u v + form v v := by
      simp only [form, Pi.add_apply]; ring
    linarith
  · have := hu.2; have := hv.2
    simp only [Pi.add_apply]; linarith

/-- The reversed triangle inequality: for future-directed timelike vectors the straight path is
the longest, `τ(u) + τ(v) ≤ τ(u + v)`. -/
theorem triangle_reversed {u v : Fin 2 → ℝ} (hu : Future u) (hv : Future v) :
    tau u + tau v ≤ tau (u + v) := by
  have hp := form_pos_of_future hu hv
  have hA : 0 ≤ form u u := le_of_lt hu.1
  have hB : 0 ≤ form v v := le_of_lt hv.1
  have hcs := cauchy_schwarz_reversed u v
  unfold tau
  set a := √(form u u) with ha
  set b := √(form v v) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = form u u := Real.sq_sqrt hA
  have hb2 : b ^ 2 = form v v := Real.sq_sqrt hB
  have hab : a * b ≤ form u v := by
    by_contra hlt
    rw [not_le] at hlt
    have : form u v ^ 2 < (a * b) ^ 2 := by nlinarith
    have : (a * b) ^ 2 = form u u * form v v := by rw [mul_pow, ha2, hb2]
    linarith
  have hsum : form (u + v) (u + v) = form u u + 2 * form u v + form v v := by
    simp only [form, Pi.add_apply]; ring
  apply Real.le_sqrt_of_sq_le
  rw [hsum]
  nlinarith

/-- The twin paradox in numbers: the traveller goes out along `(5, 3)` and back along `(5, -3)`
and ages `4 + 4 = 8`; the twin who stays, along `(10, 0)`, ages `10`. -/
theorem twin_paradox :
    tau ![5, 3] + tau ![5, -3] = 8 ∧ tau (![5, 3] + ![5, -3]) = 10 := by
  have h4 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h10 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have e1 : form ![5, 3] ![5, 3] = 16 := by simp [form]; norm_num
  have e2 : form ![5, -3] ![5, -3] = 16 := by simp [form]; norm_num
  have e3 : form (![5, 3] + ![5, -3]) (![5, 3] + ![5, -3]) = 100 := by simp [form]; norm_num
  unfold tau
  rw [e1, e2, e3, h4, h10]
  norm_num

/-! ## Boosts -/

/-- The boost of rapidity `η`. -/
noncomputable def boost (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh η, sinh η; sinh η, cosh η]

/-- A boost in coordinates. -/
theorem boost_mulVec (η : ℝ) (u : Fin 2 → ℝ) :
    (boost η).mulVec u = ![cosh η * u 0 + sinh η * u 1, sinh η * u 0 + cosh η * u 1] := by
  ext i
  fin_cases i <;> simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A boost preserves the Minkowski form. -/
theorem boost_form (η : ℝ) (u v : Fin 2 → ℝ) :
    form ((boost η).mulVec u) ((boost η).mulVec v) = form u v := by
  simp only [boost_mulVec, form]
  simp
  linear_combination (u 0 * v 0 - u 1 * v 1) * cosh_sq η

/-- The same in matrices: `Bᵀ η B = η` with `η = diag(1, -1)`. -/
theorem boost_gram (η : ℝ) :
    (boost η)ᵀ * !![(1 : ℝ), 0; 0, -1] * boost η = !![(1 : ℝ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (cosh_sq η) | linear_combination -(cosh_sq η)

/-- Rapidities add: the composition of two boosts is the boost of the sum. -/
theorem boost_mul (a b : ℝ) : boost a * boost b = boost (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two, cosh_add, sinh_add] <;> ring

/-- The boost of rapidity zero is the identity. -/
theorem boost_zero : boost 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost]

/-- The inverse of a boost is the boost of the opposite rapidity. -/
theorem boost_neg (η : ℝ) : boost η * boost (-η) = 1 := by
  rw [boost_mul, add_neg_cancel, boost_zero]

/-- A boost has determinant one. -/
theorem boost_det (η : ℝ) : (boost η).det = 1 := by
  rw [boost, Matrix.det_fin_two_of]
  linear_combination cosh_sq η

open scoped Matrix.Norms.Operator in
/-- A boost is the exponential of `η` times the generator `!![0, 1; 1, 0]`
(`MatrixExp.exp_boost`). -/
theorem boost_eq_exp (η : ℝ) : boost η = NormedSpace.exp (η • !![(0 : ℝ), 1; 1, 0]) :=
  (MatrixExp.exp_boost η).symm

/-- The boost carries the clock at rest to the worldline of velocity `tanh η`. -/
theorem boost_velocity (η : ℝ) :
    (boost η).mulVec ![1, 0] 1 / (boost η).mulVec ![1, 0] 0 = tanh η := by
  rw [boost_mulVec, tanh_eq_sinh_div_cosh]
  simp

/-- The addition of velocities: `tanh (a + b) = (tanh a + tanh b)/(1 + tanh a tanh b)`. -/
theorem tanh_add (a b : ℝ) :
    tanh (a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b) := by
  have ha := (cosh_pos a).ne'
  have hb := (cosh_pos b).ne'
  have hab : cosh a * cosh b + sinh a * sinh b ≠ 0 := by
    rw [← cosh_add]; exact (cosh_pos _).ne'
  simp only [tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  field_simp

/-- The addition of velocities in numbers: `3/5` and `3/5` give `15/17`, not `6/5`. -/
theorem velocity_addition_example : ((3 : ℝ) / 5 + 3 / 5) / (1 + 3 / 5 * (3 / 5)) = 15 / 17 := by
  norm_num

/-- The composed velocity of two velocities below that of light stays below it. -/
theorem velocity_addition_lt_one {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    |(u + v) / (1 + u * v)| < 1 := by
  rw [abs_lt] at hu hv
  have hpos : 0 < 1 + u * v := by nlinarith
  rw [abs_lt, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> nlinarith

/-- Lorentz's factor: `γ = cosh η = 1/√(1 - v²)` with `v = tanh η`. -/
theorem gamma (η : ℝ) : cosh η = 1 / √(1 - tanh η ^ 2) := by
  have hc := cosh_pos η
  have h : 1 - tanh η ^ 2 = (1 / cosh η) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination cosh_sq η
  rw [h, Real.sqrt_sq (by positivity)]
  field_simp

/-- At the velocity `3/5`: `γ = 5/4`, `γ v = 3/4`, and Doppler's factors are `2` and `1/2`. -/
theorem three_fifths {η : ℝ} (h : tanh η = 3 / 5) :
    cosh η = 5 / 4 ∧ sinh η = 3 / 4 ∧ exp η = 2 ∧ exp (-η) = 1 / 2 := by
  have hc := cosh_pos η
  rw [tanh_eq_sinh_div_cosh, div_eq_iff hc.ne'] at h
  have hsq := cosh_sq η
  have hc' : cosh η = 5 / 4 := by
    have : (cosh η - 5 / 4) * (cosh η + 5 / 4) = 0 := by rw [h] at hsq; nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  have hs' : sinh η = 3 / 4 := by rw [h, hc']; norm_num
  refine ⟨hc', hs', ?_, ?_⟩
  · rw [← cosh_add_sinh, hc', hs']; norm_num
  · rw [← cosh_sub_sinh, hc', hs']; norm_num

/-- The same factor from the velocity alone: `1/√(1 - (3/5)²) = 5/4`. -/
theorem gamma_three_fifths : 1 / √(1 - ((3 : ℝ) / 5) ^ 2) = 5 / 4 := by
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Time dilation: the proper time `τ` of a clock at rest is the coordinate time `τ cosh η` of
the frame in which the clock moves. -/
theorem time_dilation (η τ : ℝ) : (boost η).mulVec ![τ, 0] 0 = cosh η * τ := by
  rw [boost_mulVec]; simp

/-- Length contraction: a rod of length one at rest (its ends are the worldlines `x = 0` and
`x = 1`), seen in the frame of rapidity `η` at one moment of that frame's time, has the
length `1 / cosh η`. -/
theorem length_contraction (η t t' : ℝ)
    (h : (boost (-η)).mulVec ![t, 1] 0 = (boost (-η)).mulVec ![t', 0] 0) :
    (boost (-η)).mulVec ![t, 1] 1 - (boost (-η)).mulVec ![t', 0] 1 = 1 / cosh η := by
  have hc := cosh_pos η
  simp only [boost_mulVec, cosh_neg, sinh_neg] at h ⊢
  rw [eq_div_iff hc.ne']
  simp at h ⊢
  linear_combination (-sinh η) * h + cosh_sq η

/-! ## Mirrors: two mirrors make a boost -/

/-- The mirror in the timelike line through `(cosh a, sinh a)`. Its normal is the spacelike unit
vector `n = (sinh a, cosh a)`, and the mirror is `x ↦ x + 2⟨n, x⟩ n`. -/
noncomputable def mirror (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh (2 * a), -sinh (2 * a); sinh (2 * a), -cosh (2 * a)]

/-- A mirror in coordinates. -/
theorem mirror_mulVec (a : ℝ) (x : Fin 2 → ℝ) :
    (mirror a).mulVec x =
      ![cosh (2 * a) * x 0 - sinh (2 * a) * x 1, sinh (2 * a) * x 0 - cosh (2 * a) * x 1] := by
  ext i
  fin_cases i <;> simp [mirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The mirror is the reflection `x ↦ x - 2 (⟨n, x⟩/⟨n, n⟩) n` with `⟨n, n⟩ = -1`. -/
theorem mirror_eq_reflection (a : ℝ) (x : Fin 2 → ℝ) :
    (mirror a).mulVec x = x + (2 * form ![sinh a, cosh a] x) • ![sinh a, cosh a] := by
  rw [mirror_mulVec]
  ext i
  fin_cases i <;>
    simp [form, cosh_two_mul, sinh_two_mul] <;>
    first | linear_combination (x 0) * cosh_sq a | linear_combination (x 1) * cosh_sq a

/-- The mirror fixes its line and turns its normal around. -/
theorem mirror_fixes (a : ℝ) :
    (mirror a).mulVec ![cosh a, sinh a] = ![cosh a, sinh a] ∧
    (mirror a).mulVec ![sinh a, cosh a] = -![sinh a, cosh a] := by
  constructor <;>
  · rw [mirror_mulVec]
    ext i
    fin_cases i <;> simp [-mul_eq_zero, cosh_two_mul, sinh_two_mul] <;>
      first
      | linear_combination (cosh a) * cosh_sq a
      | linear_combination (sinh a) * cosh_sq a
      | linear_combination (-cosh a) * cosh_sq a
      | linear_combination (-sinh a) * cosh_sq a

/-- A mirror preserves the Minkowski form. -/
theorem mirror_form (a : ℝ) (u v : Fin 2 → ℝ) :
    form ((mirror a).mulVec u) ((mirror a).mulVec v) = form u v := by
  simp only [mirror_mulVec, form]
  simp
  linear_combination (u 0 * v 0 - u 1 * v 1) * cosh_sq (2 * a)

/-- A mirror is an involution of determinant `-1`. -/
theorem mirror_sq_det (a : ℝ) : mirror a * mirror a = 1 ∧ (mirror a).det = -1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mirror, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (cosh_sq (2 * a))
  · rw [mirror, Matrix.det_fin_two_of]
    linear_combination -(cosh_sq (2 * a))

/-- Two mirrors make a motion: the mirrors in the timelike lines of rapidities `a` and `b`
compose to the boost of rapidity `2(b - a)` (Reference Point `two-mirrors` in the Minkowski plane). -/
theorem mirror_mul (a b : ℝ) : mirror b * mirror a = boost (2 * (b - a)) := by
  have e : 2 * (b - a) = 2 * b + -(2 * a) := by ring
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirror, boost, Matrix.mul_apply, Fin.sum_univ_two, cosh_add, sinh_add] <;> ring

/-- The mirrors in the spacelike lines (the opposite matrices, which fix the normal and turn
the timelike line around) compose to the same boost. -/
theorem mirror_neg_mul (a b : ℝ) : (-mirror b) * (-mirror a) = boost (2 * (b - a)) := by
  rw [neg_mul_neg, mirror_mul]

/-- The two coordinate mirrors: `diag(1, -1)` turns space around, `diag(-1, 1)` turns time
around; both preserve the form and their product is `-1`. -/
theorem coordinate_mirrors :
    mirror 0 = !![(1 : ℝ), 0; 0, -1] ∧ -mirror 0 = !![(-1 : ℝ), 0; 0, 1] ∧
    mirror 0 * (-mirror 0) = -1 := by
  have h : mirror 0 = !![(1 : ℝ), 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mirror]
  refine ⟨h, ?_, ?_⟩
  · rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [mul_neg, (mirror_sq_det 0).1]

/-- The boost of the Minkowski plane is the upper left block of the boost
`HyperbolicQuantum.boostX` of `ℝ^{1,2}` (the one of Reference Point `two-mirrors`). -/
theorem boost_eq_boostX (η : ℝ) (i j : Fin 2) :
    HyperbolicQuantum.boostX η (Fin.castSucc i) (Fin.castSucc j) = boost η i j := by
  fin_cases i <;> fin_cases j <;> simp [HyperbolicQuantum.boostX, boost]

/-- The dictionary of signs: the form of this file is minus the product
`HyperbolicQuantum.mink` on the plane `x₂ = 0`. -/
theorem form_eq_neg_mink (u v : Fin 2 → ℝ) :
    form u v = -HyperbolicQuantum.mink ![u 0, u 1, 0] ![v 0, v 1, 0] := by
  simp [form, HyperbolicQuantum.mink]
  ring

/-! ## Signature -/

/-- The matrix of the Minkowski form of `ℝ^{1,3}` has determinant `-1`. -/
theorem det_eta : (Matrix.diagonal ![(1 : ℝ), -1, -1, -1]).det = -1 := by
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The form `x² - y²` is not definite: it takes both signs, and vanishes on a vector that is
not zero. -/
theorem indefinite :
    Timelike ![1, 0] ∧ Spacelike ![0, 1] ∧ Null ![1, 1] ∧ (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Timelike, form]
  · simp [Spacelike, form]
  · simp [Null, form]
  · intro h
    have := congrFun h 0
    simp at this

/-- Sylvester's law of inertia, existence (Mathlib's
`QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared`): every real quadratic form in
finite dimension is a sum of squares with the weights `1`, `0`, `-1`. -/
theorem sylvester {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) :
    ∃ w : Fin (Module.finrank ℝ M) → ℝ, (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) :=
  Q.equivalent_one_zero_neg_one_weighted_sum_squared

/-- Sylvester's law of inertia, uniqueness (Mathlib's `QuadraticMap.Equivalent.sigPos_eq`):
equivalent forms have the same number of positive squares. -/
theorem sylvester_unique {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] {Q : QuadraticForm ℝ M} {Q' : QuadraticForm ℝ M'}
    (h : QuadraticMap.Equivalent Q Q') : sigPos Q = sigPos Q' ∧ sigNeg Q = sigNeg Q' :=
  ⟨h.sigPos_eq, h.sigNeg_eq⟩

/-- The signature of Minkowski's form `t² - x² - y² - z²` is `(1, 3)`: one positive square and
three negative ones, in every basis. -/
theorem signature_minkowski :
    sigPos (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, -1]) = 1 ∧
    sigNeg (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, -1]) = 3 := by
  rw [QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  have h1 : {i : Fin 4 | (0 : ℝ) < ![(1 : ℝ), -1, -1, -1] i} = {0} := by
    ext i; fin_cases i <;> simp
  have h2 : {i : Fin 4 | ![(1 : ℝ), -1, -1, -1] i < 0} = ({0} : Set (Fin 4))ᶜ := by
    ext i; fin_cases i <;> simp
  rw [h1, h2, Set.ncard_singleton]
  refine ⟨rfl, ?_⟩
  have := Set.ncard_add_ncard_compl ({0} : Set (Fin 4))
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-! ## Quadrics: the hyperbolic line and de Sitter's circle -/

/-- The hyperbola `t² - x² = 1`, by the rapidity: the point `(cosh s, sinh s)` is on it, its
velocity is `(sinh s, cosh s)`, and the velocity is spacelike of square `-1` and orthogonal to
the point. With the sign changed the induced metric is positive: the hyperbolic line, the
section `x₂ = 0` of the hyperboloid model. -/
theorem hyperbola (s : ℝ) :
    form ![cosh s, sinh s] ![cosh s, sinh s] = 1 ∧
    HasDerivAt (fun t => (![cosh t, sinh t] : Fin 2 → ℝ)) ![sinh s, cosh s] s ∧
    form ![sinh s, cosh s] ![sinh s, cosh s] = -1 ∧
    form ![cosh s, sinh s] ![sinh s, cosh s] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [form]; linear_combination cosh_sq s
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cosh s
    · simpa using Real.hasDerivAt_sinh s
  · simp [form]; linear_combination -(cosh_sq s)
  · simp [form]; ring

/-- The point of the hyperbola `t² - x² = 1` at the rapidity `s` is the boost of the point
`(1, 0)`: the boosts move the hyperbolic line along itself. -/
theorem hyperbola_boost (s : ℝ) : (boost s).mulVec ![1, 0] = ![cosh s, sinh s] := by
  rw [boost_mulVec]; simp

/-- The hyperbola `x² - t² = 1` (de Sitter's space in `1 + 1` dimensions): the point
`(sinh s, cosh s)` is on it, and its velocity `(cosh s, sinh s)` is timelike of square `+1`:
the curve is the worldline of an observer and `s` is the proper time. -/
theorem deSitter (s : ℝ) :
    form ![sinh s, cosh s] ![sinh s, cosh s] = -1 ∧
    HasDerivAt (fun t => (![sinh t, cosh t] : Fin 2 → ℝ)) ![cosh s, sinh s] s ∧
    form ![cosh s, sinh s] ![cosh s, sinh s] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [form]; linear_combination -(cosh_sq s)
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_sinh s
    · simpa using Real.hasDerivAt_cosh s
  · simp [form]; linear_combination cosh_sq s

/-- The worldline of uniform acceleration `a`, by the proper time `τ`:
`(t, x) = (sinh (a τ)/a, cosh (a τ)/a)`. -/
noncomputable def accel (a τ : ℝ) : Fin 2 → ℝ := ![sinh (a * τ) / a, cosh (a * τ) / a]

/-- The velocity of the accelerated worldline: `(cosh (a τ), sinh (a τ))`. -/
noncomputable def accelVel (a τ : ℝ) : Fin 2 → ℝ := ![cosh (a * τ), sinh (a * τ)]

/-- The accelerated worldline lies on the hyperbola `x² - t² = 1/a²`; its velocity has square
one, so `τ` is the proper time; its acceleration `(a sinh (a τ), a cosh (a τ))` is spacelike
of square `-a²`. -/
theorem accel_worldline {a : ℝ} (ha : a ≠ 0) (τ : ℝ) :
    form (accel a τ) (accel a τ) = -(1 / a ^ 2) ∧
    HasDerivAt (accel a) (accelVel a τ) τ ∧
    form (accelVel a τ) (accelVel a τ) = 1 ∧
    HasDerivAt (accelVel a) ![a * sinh (a * τ), a * cosh (a * τ)] τ ∧
    form ![a * sinh (a * τ), a * cosh (a * τ)] ![a * sinh (a * τ), a * cosh (a * τ)]
      = -a ^ 2 := by
  have hlin : HasDerivAt (fun t : ℝ => a * t) a τ := by
    simpa using (hasDerivAt_id τ).const_mul a
  have hs : HasDerivAt (fun t : ℝ => sinh (a * t)) (cosh (a * τ) * a) τ :=
    (Real.hasDerivAt_sinh (a * τ)).comp τ hlin
  have hc : HasDerivAt (fun t : ℝ => cosh (a * t)) (sinh (a * τ) * a) τ :=
    (Real.hasDerivAt_cosh (a * τ)).comp τ hlin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [form, accel]
    field_simp
    linear_combination -(cosh_sq (a * τ))
  · unfold accel accelVel
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have := hs.div_const a
      simpa [ha] using this
    · have := hc.div_const a
      simpa [ha] using this
  · simp [form, accelVel]; linear_combination cosh_sq (a * τ)
  · unfold accelVel
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [mul_comm] using hc
    · simpa [mul_comm] using hs
  · simp [form]; linear_combination (-a ^ 2) * cosh_sq (a * τ)

/-- The proper time along the accelerated worldline from the rapidity `0` to the rapidity `s`
is `s / a`. -/
theorem accel_proper_time (a s : ℝ) :
    ∫ τ in (0 : ℝ)..s / a, √(form (accelVel a τ) (accelVel a τ)) = s / a := by
  have h : ∀ τ : ℝ, √(form (accelVel a τ) (accelVel a τ)) = 1 := by
    intro τ
    have : form (accelVel a τ) (accelVel a τ) = 1 := by
      simp [form, accelVel]; linear_combination cosh_sq (a * τ)
    rw [this, Real.sqrt_one]
  simp [h]

/-! ## Null coordinates and Doppler's factor -/

/-- In the null coordinates `u₀ - u₁`, `u₀ + u₁` the square of a vector is a product. -/
theorem form_null (u : Fin 2 → ℝ) : form u u = (u 0 - u 1) * (u 0 + u 1) := by
  simp only [form]; ring

/-- The form itself in null coordinates: the symmetric product of the two coordinates. -/
theorem form_null_polar (u v : Fin 2 → ℝ) :
    form u v = ((u 0 - u 1) * (v 0 + v 1) + (u 0 + u 1) * (v 0 - v 1)) / 2 := by
  simp only [form]; ring

/-- A boost is diagonal in null coordinates: it multiplies `u₀ + u₁` by `e^{η}` and `u₀ - u₁`
by `e^{-η}` (Doppler's factors). -/
theorem boost_null (η : ℝ) (u : Fin 2 → ℝ) :
    (boost η).mulVec u 0 + (boost η).mulVec u 1 = exp η * (u 0 + u 1) ∧
    (boost η).mulVec u 0 - (boost η).mulVec u 1 = exp (-η) * (u 0 - u 1) := by
  rw [boost_mulVec]
  constructor
  · simp
    rw [← cosh_add_sinh]; ring
  · simp
    rw [← cosh_sub_sinh]; ring

/-- Doppler's factor from the velocity: `e^{η} = √((1 + v)/(1 - v))` with `v = tanh η`. -/
theorem doppler (η : ℝ) : exp η = √((1 + tanh η) / (1 - tanh η)) := by
  have hc := cosh_pos η
  have hm : cosh η - sinh η ≠ 0 := by rw [cosh_sub_sinh]; exact (exp_pos _).ne'
  have h : (1 + tanh η) / (1 - tanh η) = exp η ^ 2 := by
    rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]
    have e1 : 1 + sinh η / cosh η = (cosh η + sinh η) / cosh η := by field_simp
    have e2 : 1 - sinh η / cosh η = (cosh η - sinh η) / cosh η := by field_simp
    rw [e1, e2, div_div_div_cancel_right₀ hc.ne', div_eq_iff hm]
    linear_combination (-(cosh η + sinh η)) * cosh_sq η
  rw [h, Real.sqrt_sq (exp_pos η).le]

/-- Doppler's factor at the velocity `3/5` is `2` (and `1/2` for the receding source). -/
theorem doppler_three_fifths :
    √((1 + (3 : ℝ) / 5) / (1 - 3 / 5)) = 2 ∧ √((1 - (3 : ℝ) / 5) / (1 + 3 / 5)) = 1 / 2 := by
  constructor
  · rw [show (1 + (3 : ℝ) / 5) / (1 - 3 / 5) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show (1 - (3 : ℝ) / 5) / (1 + 3 / 5) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-! ## Numbers of lesson `lorentzian_geometry`: the hyperbolic angle and the horizon -/

/-- The square of a sum, the law of cosines of the Minkowski plane:
`⟨u + v, u + v⟩ = ⟨u, u⟩ + 2⟨u, v⟩ + ⟨v, v⟩`. -/
theorem form_add_self (u v : Fin 2 → ℝ) :
    form (u + v) (u + v) = form u u + 2 * form u v + form v v := by
  simp only [form, Pi.add_apply]; ring

/-- The hyperbolic angle: the unit future-directed vectors of the rapidities `a` and `b` have
the product `cosh (a - b)`. -/
theorem rapidity_angle (a b : ℝ) :
    form ![cosh a, sinh a] ![cosh b, sinh b] = cosh (a - b) := by
  simp [form, cosh_sub]

/-- The angle of the twins: the legs `(5, 3)` and `(5, -3)` have the product `34`, so
`cosh η = 34/16 = 17/8 = cosh (ln 4)`, and the law of cosines gives `16 + 16 + 68 = 100`. -/
theorem twin_angle :
    form ![5, 3] ![5, -3] = 34 ∧ cosh (Real.log 4) = 34 / (4 * 4) ∧
      (16 : ℝ) + 16 + 2 * 34 = 100 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp [form]; norm_num
  · rw [Real.cosh_log (by norm_num)]; norm_num

/-- A light signal sent from `x = 0` at the time `t₀ ≠ 0` towards the observer of acceleration
one, `x² - t² = 1`: the ray `x = t - t₀` meets the hyperbola at `t = (t₀² - 1)/(2 t₀)`, and
there `t + x = -1/t₀`. For `t₀ < 0` this is the observer's branch, reached at the proper time
`-ln (-t₀)`; for `t₀ > 0` the sum `t + x` is negative, the other branch: the signal never
arrives. -/
theorem signal_meets {t₀ : ℝ} (h : t₀ ≠ 0) :
    form ![(t₀ ^ 2 - 1) / (2 * t₀), (t₀ ^ 2 - 1) / (2 * t₀) - t₀]
        ![(t₀ ^ 2 - 1) / (2 * t₀), (t₀ ^ 2 - 1) / (2 * t₀) - t₀] = -1 ∧
      (t₀ ^ 2 - 1) / (2 * t₀) + ((t₀ ^ 2 - 1) / (2 * t₀) - t₀) = -1 / t₀ := by
  constructor
  · simp [form]; field_simp; ring
  · field_simp; ring

/-! ## The reversed triangle inequality in `1 + 3` dimensions -/

/-- The proper time of a vector of `ℝ^{1,3}`: `τ(u) = √⟨u, u⟩`. -/
noncomputable def tau4 (u : Fin 4 → ℝ) : ℝ := √(form4 u u)

/-- The square of a sum in `ℝ^{1,3}`. -/
theorem form4_add_self (u v : Fin 4 → ℝ) :
    form4 (u + v) (u + v) = form4 u u + 2 * form4 u v + form4 v v := by
  simp only [form4, Pi.add_apply]; ring

/-- Two future-directed timelike vectors of `ℝ^{1,3}` have a positive product. The method: the
Cauchy–Schwarz inequality of the three space components. -/
theorem form4_pos_of_future {u v : Fin 4 → ℝ} (hu : 0 < form4 u u) (hu0 : 0 < u 0)
    (hv : 0 < form4 v v) (hv0 : 0 < v 0) : 0 < form4 u v := by
  simp only [form4] at hu hv ⊢
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hU : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2 := by nlinarith
  have hV : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 := by nlinarith
  have hUV : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) <
      u 0 ^ 2 * v 0 ^ 2 := by
    apply mul_lt_mul'' hU hV <;> positivity
  have hp : 0 < u 0 * v 0 := mul_pos hu0 hv0
  have h2 : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 < u 0 * v 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_self_le_mul_self hp.le hcon
    nlinarith
  linarith

/-- The sum of two future-directed timelike vectors of `ℝ^{1,3}` is future-directed timelike. -/
theorem future_add4 {u v : Fin 4 → ℝ} (hu : 0 < form4 u u) (hu0 : 0 < u 0)
    (hv : 0 < form4 v v) (hv0 : 0 < v 0) :
    0 < form4 (u + v) (u + v) ∧ 0 < (u + v) 0 := by
  have hp := form4_pos_of_future hu hu0 hv hv0
  refine ⟨?_, ?_⟩
  · rw [form4_add_self]; linarith
  · simp only [Pi.add_apply]; linarith

/-- The reversed triangle inequality in `1 + 3` dimensions: for future-directed timelike vectors
`τ(u) + τ(v) ≤ τ(u + v)`. -/
theorem triangle_reversed4 {u v : Fin 4 → ℝ} (hu : 0 < form4 u u) (hu0 : 0 < u 0)
    (hv : 0 < form4 v v) (hv0 : 0 < v 0) : tau4 u + tau4 v ≤ tau4 (u + v) := by
  have hp := form4_pos_of_future hu hu0 hv hv0
  have hcs := cauchy_schwarz_reversed4 u v hu hv
  unfold tau4
  set a := √(form4 u u) with ha
  set b := √(form4 v v) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = form4 u u := Real.sq_sqrt hu.le
  have hb2 : b ^ 2 = form4 v v := Real.sq_sqrt hv.le
  have hab : a * b ≤ form4 u v := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : form4 u v ^ 2 < (a * b) ^ 2 := by nlinarith
    have h2 : (a * b) ^ 2 = form4 u u * form4 v v := by rw [mul_pow, ha2, hb2]
    linarith
  apply Real.le_sqrt_of_sq_le
  rw [form4_add_self]
  nlinarith

/-- Three legs against one: the way `(2, 1)`, `(6, 0)`, `(2, -1)` between the events `(0, 0)` and
`(10, 0)` takes the proper time `2√3 + 6`, more than the `8` of the sharp turn and less than the
`10` of the straight line. -/
theorem three_legs :
    tau ![2, 1] + tau ![6, 0] + tau ![2, -1] = 2 * √3 + 6 ∧
      (8 : ℝ) < 2 * √3 + 6 ∧ 2 * √3 + 6 < 10 := by
  have h6 : √(36 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have e1 : form ![2, 1] ![2, 1] = 3 := by simp [form]; norm_num
  have e2 : form ![6, 0] ![6, 0] = 36 := by simp [form]; norm_num
  have e3 : form ![2, -1] ![2, -1] = 3 := by simp [form]; norm_num
  have hs : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · unfold tau; rw [e1, e2, e3, h6]; ring
  · nlinarith
  · nlinarith

/-! ## Every dimension, and curves

The inequalities of the lesson for the form `⟨u, v⟩ = u₀ v₀ - (x, y)` of `ℝ × V`, where `V` is any
real inner product space; `V = ℝⁿ⁻¹` gives `ℝ^{1,n-1}`. Then the longest path, for every curve:
smooth, or with corners. The method for curves: with `w = q - p`, the inequality
`τ(w) τ(γ') ≤ ⟨w, γ'⟩` is integrated, and the right-hand side gives `⟨w, w⟩ = τ(w)²`. -/

section EveryDimension

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Minkowski form of `ℝ × V`, time first: `⟨u, v⟩ = u₀ v₀ - (x, y)`. -/
def dot (u v : ℝ × V) : ℝ := u.1 * v.1 - ⟪u.2, v.2⟫

/-- A future-directed timelike vector: its time is larger than the length of its space part. -/
def Ahead (u : ℝ × V) : Prop := ‖u.2‖ < u.1

/-- The proper time of a vector, `τ(u) = √⟨u, u⟩`. -/
noncomputable def proper (u : ℝ × V) : ℝ := √(dot u u)

/-- For `V = ℝ` this is the form of the plane. -/
theorem dot_plane (u v : Fin 2 → ℝ) : dot (u 0, u 1) (v 0, v 1) = form u v := by
  simp only [dot, form, RCLike.inner_apply, conj_trivial]
  ring

/-- For `V = ℝ³` it is the form of `ℝ^{1,3}`. -/
theorem dot_four (u v : Fin 4 → ℝ) :
    dot (u 0, !₂[u 1, u 2, u 3]) (v 0, !₂[v 1, v 2, v 3]) = form4 u v := by
  simp only [dot, form4, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

theorem dot_self (u : ℝ × V) : dot u u = u.1 ^ 2 - ‖u.2‖ ^ 2 := by
  simp only [dot, real_inner_self_eq_norm_sq]; ring

theorem dot_add_self (u v : ℝ × V) : dot (u + v) (u + v) = dot u u + 2 * dot u v + dot v v := by
  simp only [dot, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
    real_inner_comm v.2 u.2]
  ring

theorem dot_smul (u v : ℝ × V) (c : ℝ) : dot u (c • v) = c * dot u v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring

theorem dot_smul_self (u : ℝ × V) (c : ℝ) : dot (c • u) (c • u) = c ^ 2 * dot u u := by
  simp only [dot_self, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow, sq_abs,
    Real.norm_eq_abs]
  ring

/-- `Ahead` in words of the form: timelike, with a positive time. -/
theorem ahead_iff (u : ℝ × V) : Ahead u ↔ 0 < dot u u ∧ 0 < u.1 := by
  rw [dot_self]
  constructor
  · intro h
    have h0 : 0 < u.1 := (norm_nonneg _).trans_lt h
    exact ⟨by have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero; linarith, h0⟩
  · rintro ⟨h, h0⟩
    exact lt_of_pow_lt_pow_left₀ 2 h0.le (by linarith)

omit [InnerProductSpace ℝ V] in
theorem Ahead.pos {u : ℝ × V} (hu : Ahead u) : 0 < u.1 := (norm_nonneg _).trans_lt hu

theorem Ahead.dot_pos {u : ℝ × V} (hu : Ahead u) : 0 < dot u u := ((ahead_iff u).1 hu).1

theorem Ahead.proper_pos {u : ℝ × V} (hu : Ahead u) : 0 < proper u := Real.sqrt_pos.2 hu.dot_pos

theorem Ahead.proper_sq {u : ℝ × V} (hu : Ahead u) : proper u ^ 2 = dot u u :=
  Real.sq_sqrt hu.dot_pos.le

omit [InnerProductSpace ℝ V] in
/-- The sum of two future-directed timelike vectors is one. -/
theorem Ahead.add {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) : Ahead (u + v) :=
  (norm_add_le _ _).trans_lt (add_lt_add hu hv)

theorem proper_smul (u : ℝ × V) {c : ℝ} (hc : 0 ≤ c) : proper (c • u) = c * proper u := by
  rw [proper, dot_smul_self, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, proper]

/-- Everything orthogonal to a timelike vector is spacelike. -/
theorem spacelike_of_orthogonal {u w : ℝ × V} (hu : 0 < dot u u) (h : dot u w = 0) (hw : w ≠ 0) :
    dot w w < 0 := by
  rw [dot_self] at hu ⊢
  have h1 : u.1 * w.1 = ⟪u.2, w.2⟫ := by simp only [dot] at h; linarith
  have h2 : (u.1 * w.1) ^ 2 ≤ ‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 := by
    rw [h1, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h3 : 0 < u.1 ^ 2 := by nlinarith [sq_nonneg ‖u.2‖]
  by_cases hy : w.2 = 0
  · exfalso
    rw [hy, norm_zero] at h2
    have h4 : u.1 * w.1 = 0 := by nlinarith [sq_nonneg (u.1 * w.1)]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [h5] at h3; norm_num at h3
    · exact hw (Prod.ext h5 hy)
  · have h4 : 0 < ‖w.2‖ ^ 2 := by have := norm_pos_iff.2 hy; positivity
    have h5 : u.1 ^ 2 * w.1 ^ 2 < u.1 ^ 2 * ‖w.2‖ ^ 2 := by nlinarith
    have := lt_of_mul_lt_mul_left h5 h3.le
    linarith

/-- The orthogonal splitting `v = λ u + w` along a timelike vector `u`. -/
theorem splitting {u : ℝ × V} (hu : 0 < dot u u) (v : ℝ × V) :
    dot u (v - (dot u v / dot u u) • u) = 0 ∧
      dot u v ^ 2 - dot u u * dot v v =
        -(dot u u * dot (v - (dot u v / dot u u) • u) (v - (dot u v / dot u u) • u)) := by
  have h1 : ∀ c : ℝ, dot u (v - c • u) = dot u v - c * dot u u := fun c => by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, inner_sub_right,
      real_inner_smul_right, smul_eq_mul]
    ring
  have h2 : ∀ c : ℝ, dot (v - c • u) (v - c • u) = dot v v - 2 * c * dot u v + c ^ 2 * dot u u :=
    fun c => by
      simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul,
        real_inner_comm v.2 u.2]
      ring
  constructor
  · rw [h1, div_mul_cancel₀ _ hu.ne', sub_self]
  · rw [h2]; field_simp; ring

/-- The reversed Cauchy–Schwarz inequality in every dimension: `u` timelike, `v` any vector. -/
theorem cauchy_schwarz_any {u : ℝ × V} (hu : 0 < dot u u) (v : ℝ × V) :
    dot u u * dot v v ≤ dot u v ^ 2 := by
  obtain ⟨h1, h2⟩ := splitting hu v
  by_cases hw : v - (dot u v / dot u u) • u = 0
  · rw [hw] at h2
    simp only [dot, Prod.fst_zero, Prod.snd_zero, inner_zero_right] at h2 ⊢
    linarith
  · have := mul_neg_of_pos_of_neg hu (spacelike_of_orthogonal hu h1 hw)
    linarith

/-- Equality holds exactly when `v` is a multiple of `u`. -/
theorem cauchy_schwarz_any_eq_iff {u : ℝ × V} (hu : 0 < dot u u) (v : ℝ × V) :
    dot u v ^ 2 = dot u u * dot v v ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := splitting hu v
    refine ⟨dot u v / dot u u, ?_⟩
    by_contra hw
    have := mul_neg_of_pos_of_neg hu (spacelike_of_orthogonal hu h1 (sub_ne_zero.2 hw))
    linarith
  · rintro ⟨c, rfl⟩
    rw [dot_smul, dot_smul_self]; ring

/-- The excess for two future-directed timelike vectors is a sum of two squares. -/
theorem excess {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) :
    2 * (u.1 * v.1) * (dot u v - proper u * proper v) =
      (v.1 * proper u - u.1 * proper v) ^ 2 + ‖v.1 • u.2 - u.1 • v.2‖ ^ 2 := by
  have h1 : ‖v.1 • u.2 - u.1 • v.2‖ ^ 2 =
      v.1 ^ 2 * ‖u.2‖ ^ 2 - 2 * (u.1 * v.1) * ⟪u.2, v.2⟫ + u.1 ^ 2 * ‖v.2‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h2 := hu.proper_sq
  have h3 := hv.proper_sq
  rw [dot_self] at h2 h3
  rw [h1, dot]
  linear_combination (-v.1 ^ 2) * h2 - u.1 ^ 2 * h3

/-- `⟨u, v⟩ ≥ τ(u) τ(v)` for future-directed timelike vectors, in every dimension. -/
theorem product_any {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) :
    proper u * proper v ≤ dot u v := by
  have h := excess hu hv
  have h0 : 0 < 2 * (u.1 * v.1) := by have := hu.pos; have := hv.pos; positivity
  have h1 : 0 ≤ 2 * (u.1 * v.1) * (dot u v - proper u * proper v) := by rw [h]; positivity
  have := nonneg_of_mul_nonneg_right h1 h0
  linarith

/-- Equality holds exactly for parallel vectors. -/
theorem product_any_eq_iff {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) :
    dot u v = proper u * proper v ↔ v = (v.1 / u.1) • u := by
  have hu0 := hu.pos
  constructor
  · intro he
    have h := excess hu hv
    rw [he, sub_self, mul_zero] at h
    have h1 : ‖v.1 • u.2 - u.1 • v.2‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (v.1 * proper u - u.1 * proper v), sq_nonneg ‖v.1 • u.2 - u.1 • v.2‖]
    have h2 : v.1 • u.2 = u.1 • v.2 := by
      rw [← sub_eq_zero, ← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.1 h1
    refine Prod.ext ?_ ?_
    · simp [hu0.ne']
    · rw [Prod.smul_snd, div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ hu0.ne']
  · intro he
    have hc : 0 < v.1 / u.1 := div_pos hv.pos hu0
    have h1 : proper v = v.1 / u.1 * proper u := by
      conv_lhs => rw [he]
      exact proper_smul u hc.le
    have h2 : dot u v = v.1 / u.1 * dot u u := by
      conv_lhs => rw [he]
      exact dot_smul _ _ _
    rw [h1, h2, ← hu.proper_sq]; ring

/-- The hyperbolic angle: one number `η ≥ 0` with `cosh η = ⟨u, v⟩ / (τ(u) τ(v))`. -/
theorem hyperbolic_angle {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) :
    ∃! η : ℝ, 0 ≤ η ∧ cosh η = dot u v / (proper u * proper v) := by
  have h1 : 1 ≤ dot u v / (proper u * proper v) := by
    rw [one_le_div (mul_pos hu.proper_pos hv.proper_pos)]; exact product_any hu hv
  refine ⟨arcosh (dot u v / (proper u * proper v)), ⟨arcosh_nonneg h1, cosh_arcosh h1⟩, ?_⟩
  rintro η ⟨h2, h3⟩
  exact cosh_injOn h2 (arcosh_nonneg h1) (h3.trans (cosh_arcosh h1).symm)

/-- The reversed triangle inequality in every dimension. -/
theorem triangle_any {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) :
    proper u + proper v ≤ proper (u + v) := by
  have h := product_any hu hv
  apply Real.le_sqrt_of_sq_le
  rw [dot_add_self, ← hu.proper_sq, ← hv.proper_sq]
  nlinarith

/-- Equality holds exactly for parallel vectors. -/
theorem triangle_any_eq_iff {u v : ℝ × V} (hu : Ahead u) (hv : Ahead v) :
    proper (u + v) = proper u + proper v ↔ v = (v.1 / u.1) • u := by
  rw [← product_any_eq_iff hu hv]
  have h2 := (hu.add hv).proper_sq
  rw [dot_add_self, ← hu.proper_sq, ← hv.proper_sq] at h2
  constructor
  · intro h; rw [h] at h2; linarith
  · intro h
    rw [h] at h2
    have h3 : proper (u + v) ^ 2 = (proper u + proper v) ^ 2 := by linarith
    exact (pow_left_inj₀ (hu.add hv).proper_pos.le
      (add_pos hu.proper_pos hv.proper_pos).le two_ne_zero).1 h3

/-- A polygon with future-directed timelike sides is not longer than the segment between its
ends. -/
theorem polygon {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ × V)
    (hu : ∀ i ∈ s, Ahead (u i)) :
    Ahead (∑ i ∈ s, u i) ∧ ∑ i ∈ s, proper (u i) ≤ proper (∑ i ∈ s, u i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hu i
  | cons i s hi hs ih =>
    have h1 := hu i (Finset.mem_cons_self i s)
    obtain ⟨h2, h3⟩ := ih fun j hj => hu j (Finset.mem_cons_of_mem hj)
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ⟨h1.add h2, (by linarith : _ ≤ _).trans (triangle_any h1 h2)⟩

/-- A timelike vector with a positive product with one future-directed vector is future-directed. -/
theorem ahead_of_dot_pos {u w : ℝ × V} (hw : Ahead w) (hu : 0 < dot u u) (h : 0 < dot w u) :
    Ahead u := by
  rw [dot_self] at hu
  have h1 : ‖u.2‖ < |u.1| := by
    rw [← abs_of_nonneg (norm_nonneg u.2)]; exact sq_lt_sq.1 (by linarith)
  rcases lt_or_ge 0 u.1 with h0 | h0
  · rwa [abs_of_pos h0] at h1
  · exfalso
    rw [abs_of_nonpos h0] at h1
    have h2 : -⟪w.2, u.2⟫ ≤ ‖w.2‖ * ‖u.2‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h3 : ‖w.2‖ * ‖u.2‖ ≤ w.1 * ‖u.2‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hw) (norm_nonneg _)
    have h4 : w.1 * ‖u.2‖ < w.1 * -u.1 := mul_lt_mul_of_pos_left h1 hw.pos
    simp only [dot] at h
    linarith

/-- Orthogonal to a future-directed timelike vector there is a spacelike unit vector. -/
theorem exists_across [Nontrivial V] {w : ℝ × V} (hw : Ahead w) :
    ∃ n : ℝ × V, dot w n = 0 ∧ dot n n = -1 := by
  obtain ⟨e, he, hx⟩ : ∃ e : V, ‖e‖ = 1 ∧ w.2 = ‖w.2‖ • e := by
    by_cases h : w.2 = 0
    · obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
      exact ⟨e, he, by rw [h, norm_zero, zero_smul]⟩
    · have h0 : ‖w.2‖ ≠ 0 := norm_ne_zero_iff.2 h
      exact ⟨‖w.2‖⁻¹ • w.2, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0],
        by rw [smul_inv_smul₀ h0]⟩
  have hT := hw.proper_pos
  have hT2 := hw.proper_sq
  rw [dot_self] at hT2
  refine ⟨(‖w.2‖ / proper w, (w.1 / proper w) • e), ?_, ?_⟩
  · have h1 : ⟪w.2, (w.1 / proper w) • e⟫ = ‖w.2‖ * (w.1 / proper w) := by
      conv_lhs => rw [hx]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    simp only [dot, h1]; ring
  · rw [dot_self]
    simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, div_pow]
    field_simp
    linarith

/-- There is no shortest path: two sides, almost null, join the ends of every future-directed
timelike vector `w` in a proper time below any `ε`. -/
theorem no_shortest [Nontrivial V] {w : ℝ × V} (hw : Ahead w) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℝ × V, Ahead u ∧ Ahead v ∧ u + v = w ∧ proper u + proper v < ε := by
  obtain ⟨n, hn, hnn⟩ := exists_across hw
  have hT := hw.proper_pos
  have hT2 := hw.proper_sq
  set δ := min (proper w / 2) (ε / 4) with hδ
  have h0 : 0 < δ := lt_min (by linarith) (by linarith)
  have h1 : δ ≤ proper w / 2 := min_le_left _ _
  have h2 : δ ≤ ε / 4 := min_le_right _ _
  have h3 : 0 ≤ proper w ^ 2 / 4 - δ ^ 2 := by nlinarith
  have key : ∀ s : ℝ, s ^ 2 = proper w ^ 2 / 4 - δ ^ 2 →
      Ahead ((1 / 2 : ℝ) • w + s • n) ∧ proper ((1 / 2 : ℝ) • w + s • n) = δ := by
    intro s hs
    have h4 : dot ((1 / 2 : ℝ) • w + s • n) ((1 / 2 : ℝ) • w + s • n) = δ ^ 2 := by
      have : dot ((1 / 2 : ℝ) • w + s • n) ((1 / 2 : ℝ) • w + s • n) =
          1 / 4 * dot w w + s * dot w n + s ^ 2 * dot n n := by
        simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left,
          inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul,
          real_inner_comm w.2 n.2]
        ring
      rw [this, hn, hnn, hs, ← hT2]; ring
    have h5 : dot w ((1 / 2 : ℝ) • w + s • n) = 1 / 2 * proper w ^ 2 := by
      have : dot w ((1 / 2 : ℝ) • w + s • n) = 1 / 2 * dot w w + s * dot w n := by
        simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_right,
          real_inner_smul_right, smul_eq_mul]
        ring
      rw [this, hn, ← hT2]; ring
    exact ⟨ahead_of_dot_pos hw (by rw [h4]; positivity) (by rw [h5]; positivity),
      by rw [proper, h4, Real.sqrt_sq h0.le]⟩
  obtain ⟨h6, h7⟩ := key (√(proper w ^ 2 / 4 - δ ^ 2)) (Real.sq_sqrt h3)
  obtain ⟨h8, h9⟩ := key (-√(proper w ^ 2 / 4 - δ ^ 2)) (by rw [neg_sq, Real.sq_sqrt h3])
  refine ⟨_, _, h6, h8, ?_, by rw [h7, h9]; linarith⟩
  module

/-- The product with a fixed vector, as a continuous linear map. -/
noncomputable def dotL (w : ℝ × V) : ℝ × V →L[ℝ] ℝ :=
  w.1 • ContinuousLinearMap.fst ℝ ℝ V - (innerSL ℝ w.2).comp (ContinuousLinearMap.snd ℝ ℝ V)

theorem dotL_apply (w u : ℝ × V) : dotL w u = dot w u := by
  simp [dotL, dot]

theorem continuous_proper : Continuous (proper : ℝ × V → ℝ) := by
  unfold proper dot; fun_prop

theorem proper_le_norm (u : ℝ × V) : proper u ≤ ‖u‖ := by
  refine le_trans ?_ (norm_fst_le u)
  rw [proper, dot_self, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖u.2‖])

/-- A future-directed timelike world line on `[a, b]` with the velocity `γ'`: it is continuous, it
has a future-directed timelike velocity except perhaps at countably many corners, and the velocity
is integrable. Smooth curves and polygons are both of this kind. -/
structure WorldLine (γ γ' : ℝ → ℝ × V) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn γ (Icc a b)
  velocity : ∃ s : Set ℝ, s.Countable ∧ ∀ t ∈ Ioo a b \ s, HasDerivAt γ (γ' t) t ∧ Ahead (γ' t)
  integrable : IntervalIntegrable γ' volume a b

theorem integrable_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : IntervalIntegrable (fun t => L (g t)) volume a b :=
  ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩

/-- Countably many corners do not change an integral. -/
theorem integral_corners {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : s.Countable) (h : ∀ t ∈ Ioo a b \ s, F t = G t) :
    ∫ t in a..b, F t = ∫ t in a..b, G t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hs.union (countable_singleton b)).ae_notMem volume] with t ht hta
  rw [uIoc_of_le hab] at hta
  exact h t ⟨⟨hta.1, lt_of_le_of_ne hta.2 fun h => ht (Or.inr h)⟩, fun h => ht (Or.inl h)⟩

theorem integrable_proper {g : ℝ → ℝ × V} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => proper (g t)) volume a b := by
  refine hg.norm.mono_fun (continuous_proper.comp_aestronglyMeasurable
    (intervalIntegrable_iff.1 hg).aestronglyMeasurable) ?_
  filter_upwards with t
  have h : 0 ≤ proper (g t) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg h, norm_norm]
  exact proper_le_norm _

/-- The velocity of a world line may be changed at the corners, so that it is future-directed
everywhere. -/
theorem WorldLine.clean [CompleteSpace V] {γ γ' : ℝ → ℝ × V} {a b : ℝ} (hab : a ≤ b)
    (h : WorldLine γ γ' a b) :
    ∃ g : ℝ → ℝ × V, (∀ t, Ahead (g t)) ∧ IntervalIntegrable g volume a b ∧
      (∫ t in a..b, proper (γ' t) = ∫ t in a..b, proper (g t)) ∧
      ∀ t ∈ Icc a b, γ t - γ a = ∫ s in a..t, g s := by
  classical
  obtain ⟨s, hs, hd⟩ := h.velocity
  have h1 : Ahead ((1, 0) : ℝ × V) := by simp [Ahead]
  set g : ℝ → ℝ × V := fun t => if Ahead (γ' t) then γ' t else (1, 0) with hg
  have hga : ∀ t, Ahead (g t) := fun t => by
    by_cases h2 : Ahead (γ' t)
    · simp only [hg, h2, ite_true]
    · simp only [hg, h2, ite_false]; exact h1
  have heq : ∀ t ∈ Ioo a b \ s, γ' t = g t := fun t ht => by
    simp only [hg, (hd t ht).2, ite_true]
  have hgi : IntervalIntegrable g volume a b := by
    refine h.integrable.congr_ae ?_
    rw [uIoc_of_le hab, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hs.union (countable_singleton b)).ae_notMem volume] with t ht hta
    exact heq t ⟨⟨hta.1, lt_of_le_of_ne hta.2 fun h => ht (Or.inr h)⟩, fun h => ht (Or.inl h)⟩
  refine ⟨g, hga, hgi, integral_corners hab hs fun t ht => by rw [heq t ht], fun t ht => ?_⟩
  refine (integral_eq_of_hasDerivAt_off_countable_of_le γ g ht.1 hs
    (h.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun x hx => ?_) (hgi.mono_set ?_)).symm
  · have hx' : x ∈ Ioo a b \ s := ⟨⟨hx.1.1, hx.1.2.trans_le ht.2⟩, hx.2⟩
    rw [← heq x hx']; exact (hd x hx').1
  · rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2

/-- The integral of future-directed timelike velocities is future-directed timelike. -/
theorem ahead_integral [CompleteSpace V] {g : ℝ → ℝ × V} {a b : ℝ} (hab : a < b)
    (hg : ∀ t, Ahead (g t)) (hi : IntervalIntegrable g volume a b) :
    Ahead (∫ t in a..b, g t) := by
  have h1 : (∫ t in a..b, g t).1 = ∫ t in a..b, (g t).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ V).intervalIntegral_comp_comm hi).symm
  have h2 : (∫ t in a..b, g t).2 = ∫ t in a..b, (g t).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ V).intervalIntegral_comp_comm hi).symm
  have i1 : IntervalIntegrable (fun t => (g t).1) volume a b :=
    integrable_comp (ContinuousLinearMap.fst ℝ ℝ V) hi
  have i2 : IntervalIntegrable (fun t => (g t).2) volume a b :=
    integrable_comp (ContinuousLinearMap.snd ℝ ℝ V) hi
  have h3 : 0 < ∫ t in a..b, ((g t).1 - ‖(g t).2‖) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (i1.sub i2.norm)
      (fun t _ => sub_pos.2 (hg t)) hab
  rw [intervalIntegral.integral_sub i1 i2.norm] at h3
  have h4 := intervalIntegral.norm_integral_le_integral_norm (f := fun t => (g t).2)
    (μ := volume) hab.le
  show ‖(∫ t in a..b, g t).2‖ < (∫ t in a..b, g t).1
  rw [h1, h2]; linarith

/-- **The straight timelike path is the longest.** A future-directed timelike world line from
`γ a` to `γ b` has at most the proper time of the segment. -/
theorem longest [CompleteSpace V] {γ γ' : ℝ → ℝ × V} {a b : ℝ} (hab : a < b)
    (h : WorldLine γ γ' a b) :
    Ahead (γ b - γ a) ∧ ∫ t in a..b, proper (γ' t) ≤ proper (γ b - γ a) := by
  obtain ⟨g, hg, hi, h2, hγ⟩ := h.clean hab.le
  have hw : γ b - γ a = ∫ t in a..b, g t := hγ b (right_mem_Icc.2 hab.le)
  have h1 : Ahead (γ b - γ a) := by rw [hw]; exact ahead_integral hab hg hi
  refine ⟨h1, ?_⟩
  rw [h2]
  set w := γ b - γ a with hwdef
  have h3 : proper w * ∫ t in a..b, proper (g t) ≤ proper w ^ 2 := by
    rw [h1.proper_sq, ← intervalIntegral.integral_const_mul]
    calc ∫ t in a..b, proper w * proper (g t) ≤ ∫ t in a..b, dotL w (g t) :=
          intervalIntegral.integral_mono_on hab.le ((integrable_proper hi).const_mul _)
            (integrable_comp (dotL w) hi) fun t _ => by
              rw [dotL_apply]; exact product_any h1 (hg t)
      _ = dot w w := by rw [(dotL w).intervalIntegral_comp_comm hi, ← hw, dotL_apply]
  have h4 := h1.proper_pos
  nlinarith

/-- Only the segment is that long: a world line with the proper time of the segment runs along it,
always forwards. -/
theorem longest_only [CompleteSpace V] {γ γ' : ℝ → ℝ × V} {a b : ℝ} (hab : a < b)
    (h : WorldLine γ γ' a b) (he : ∫ t in a..b, proper (γ' t) = proper (γ b - γ a)) :
    ∃ f : ℝ → ℝ, f a = 0 ∧ f b = 1 ∧ StrictMonoOn f (Icc a b) ∧
      ∀ t ∈ Icc a b, γ t = γ a + f t • (γ b - γ a) := by
  have h1 := (longest hab h).1
  obtain ⟨g, hg, hi, h2, hγ⟩ := h.clean hab.le
  have hw : γ b - γ a = ∫ t in a..b, g t := hγ b (right_mem_Icc.2 hab.le)
  rw [h2] at he
  set w := γ b - γ a with hwdef
  have hw0 := h1.pos
  have i1 := (integrable_proper hi).const_mul (proper w)
  have i2 := integrable_comp (dotL w) hi
  have h3 : ∫ t in a..b, (dotL w (g t) - proper w * proper (g t)) = 0 := by
    rw [intervalIntegral.integral_sub i2 i1, (dotL w).intervalIntegral_comp_comm hi, ← hw,
      dotL_apply, intervalIntegral.integral_const_mul, he, ← h1.proper_sq]; ring
  have h4 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc a b → g t = ((g t).1 / w.1) • w := by
    have h5 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Filter.Eventually.of_forall fun t => ?_) (i2.sub i1)).1 h3
    · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h5
      filter_upwards [h5] with t ht hta
      have h6 := ht hta
      simp only [Pi.zero_apply, dotL_apply] at h6
      exact (product_any_eq_iff h1 (hg t)).1 (by linarith)
    · simp only [Pi.zero_apply, dotL_apply]
      have := product_any h1 (hg t); linarith
  have i3 : IntervalIntegrable (fun t => (g t).1 / w.1) volume a b :=
    (integrable_comp (ContinuousLinearMap.fst ℝ ℝ V) hi).div_const _
  have h7 : ∀ t ∈ Icc a b, γ t - γ a = (∫ s in a..t, (g s).1 / w.1) • w := by
    intro t ht
    rw [hγ t ht, ← intervalIntegral.integral_smul_const]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h4] with s hs hsa
    rw [uIoc_of_le ht.1] at hsa
    exact hs ⟨hsa.1, hsa.2.trans ht.2⟩
  have sub : ∀ {c d : ℝ}, c ∈ Icc a b → d ∈ Icc a b →
      IntervalIntegrable (fun t => (g t).1 / w.1) volume c d := fun hc hd => i3.mono_set (by
    rw [uIcc_of_le hab.le]; exact (convex_Icc a b).ordConnected.uIcc_subset hc hd)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  refine ⟨fun t => ∫ s in a..t, (g s).1 / w.1, by simp, ?_, ?_, fun t ht => ?_⟩
  · have h8 := congrArg Prod.fst (h7 b hb)
    simp only [Prod.smul_fst, smul_eq_mul] at h8
    show (∫ s in a..b, (g s).1 / w.1) = 1
    have : (∫ s in a..b, (g s).1 / w.1) * w.1 = 1 * w.1 := by rw [← h8, one_mul]
    exact mul_right_cancel₀ hw0.ne' this
  · intro c hc d hd hcd
    have h8 := intervalIntegral.integral_add_adjacent_intervals (sub ha hc) (sub hc hd)
    have h9 : 0 < ∫ s in c..d, (g s).1 / w.1 :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (sub hc hd)
        (fun s _ => div_pos (hg s).pos hw0) hcd
    show (∫ s in a..c, (g s).1 / w.1) < ∫ s in a..d, (g s).1 / w.1
    linarith
  · show γ t = γ a + (∫ s in a..t, (g s).1 / w.1) • w
    rw [← h7 t ht]; abel

/-- Conversely, a world line that stays on the segment has its proper time, however it runs. -/
theorem along_segment [CompleteSpace V] {γ γ' : ℝ → ℝ × V} {a b : ℝ} (hab : a < b)
    (h : WorldLine γ γ' a b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, γ t = γ a + f t • (γ b - γ a)) :
    ∫ t in a..b, proper (γ' t) = proper (γ b - γ a) := by
  have hw := (longest hab h).1.pos
  obtain ⟨s, hs, hd⟩ := h.velocity
  have h0 : ∫ t in a..b, γ' t = γ b - γ a :=
    integral_eq_of_hasDerivAt_off_countable_of_le γ γ' hab.le hs h.continuousOn
      (fun x hx => (hd x hx).1) h.integrable
  set w := γ b - γ a with hwdef
  have key : ∀ t ∈ Ioo a b \ s, proper (γ' t) = (γ' t).1 / w.1 * proper w := by
    intro t ht
    obtain ⟨d, hat⟩ := hd t ht
    have e1 : HasDerivAt (fun x => (γ x).1) (γ' t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt t d
    have e2 : HasDerivAt (fun x => γ a + (((γ x).1 - (γ a).1) / w.1) • w)
        (((γ' t).1 / w.1) • w) t := (((e1.sub_const _).div_const _).smul_const w).const_add _
    have e3 : γ =ᶠ[nhds t] fun x => γ a + (((γ x).1 - (γ a).1) / w.1) • w := by
      filter_upwards [Ioo_mem_nhds ht.1.1 ht.1.2] with x hx
      have h3 := hf x ⟨hx.1.le, hx.2.le⟩
      have h4 : (γ x).1 = (γ a).1 + f x * w.1 := congrArg Prod.fst h3
      have h5 : ((γ x).1 - (γ a).1) / w.1 = f x := by
        rw [h4, add_sub_cancel_left, mul_div_cancel_right₀ _ hw.ne']
      rw [h5]; exact h3
    have e4 : γ' t = ((γ' t).1 / w.1) • w := d.unique (e2.congr_of_eventuallyEq e3)
    conv_lhs => rw [e4]
    exact proper_smul _ (div_pos hat.pos hw).le
  rw [integral_corners hab.le hs key, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_div]
  have h6 : ∫ t in a..b, (γ' t).1 = w.1 := by
    rw [← h0]; exact (ContinuousLinearMap.fst ℝ ℝ V).intervalIntegral_comp_comm h.integrable
  rw [h6, div_self hw.ne', one_mul]

end EveryDimension

end Lorentz
