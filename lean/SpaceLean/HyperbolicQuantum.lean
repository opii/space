import Mathlib

/-!
# Hyperbolic mirrors: angle shifts, pair creation and Born–Oppenheimer (lesson `hyperbolic_reflections_born_oppenheimer`)

One mirror is an involution, `S² = 1`: an observable with the values `±1`. In Minkowski space
`ℝ^{1,2}` with `⟪x, y⟫ = -x₀y₀ + x₁y₁ + x₂y₂` the mirrors of the hyperbolic plane are the line
mirrors `S_u(x) = x - 2⟪u, x⟫u` (`⟪u, u⟫ = 1`) and the point mirrors `s_p(x) = -2⟪p, x⟫p - x`
(`⟪p, p⟫ = -1`). Two line mirrors with a common perpendicular, or two point mirrors, at the
distance `d` compose to the Lorentz boost of rapidity `2d`; one mirror carries a momentum to any
other momentum of the same mass shell.

Unlike a Euclidean translation, a boost changes angles. It multiplies `tan (θ/2)` of every light
ray by `e^{-η}` (aberration), so the ray that leaves at a right angle ends at Lobachevsky's angle
of parallelism `Π(η) = 2 arctan e^{-η}`, with `cos Π(η) = tanh η = v/c` and
`sin Π(η) = 1/cosh η = 1/γ`; it decreases strictly from `π/2` toward `0`.
Two boosts along different axes do not compose to a boost: a rotation by the Wigner angle `ω`,
`tan (ω/2) = tanh (η₁/2) tanh (η₂/2)`, is left over. It is the defect of the right triangle with the
legs `η₁`, `η₂`, and the spin cover `SU(1,1)` contains `ω/2`. A circular orbit of rapidity `η` in
velocity space encloses the area `2π (cosh η - 1)`, the Thomas rotation per orbit. The isometries
that fix a light ray move its horosphere along itself as translations of a Euclidean plane.

In quantum mechanics the same boost is a Bogoliubov transformation `b = cosh r · a + sinh r · a†`:
it keeps the commutator, and in a state that `a` annihilates the number of `b`-quanta is `sinh² r`.
A measurement filter `diag (e^{η/2}, e^{-η/2})` acts on the Bloch vector as the boost of
rapidity `η`.

For a projection `P` the operator `2P - 1` is a mirror. If `P` moves, the velocity of the pair of
mirrors `S(s) S(t)` at `s = t` is twice Kato's generator `[P', P]` of adiabatic transport. Around a
conical intersection the mirrors `cos θ σ_z + sin θ σ_x` turn their eigenvectors by `θ/2`, and one
lap gives `-1`, the sign of Longuet-Higgins.
-/

open Real Matrix

namespace HyperbolicQuantum

/-! ## Mirrors of the hyperbolic plane, in Minkowski space -/

/-- The Minkowski product of `ℝ^{1,2}`: `⟪x, y⟫ = -x₀ y₀ + x₁ y₁ + x₂ y₂`. The hyperbolic plane
is the sheet `⟪x, x⟫ = -1`, `x₀ > 0` of the hyperboloid. -/
def mink (x y : Fin 3 → ℝ) : ℝ := -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2

/-- The line mirror with the normal `u`: `S_u(x) = x - 2⟪u, x⟫ u`. For `⟪u, u⟫ = 1` it is the
reflection of the hyperbolic plane in the geodesic `u^⊥`. -/
def lineMirror (u x : Fin 3 → ℝ) : Fin 3 → ℝ := x - (2 * mink u x) • u

/-- The point mirror (geodesic symmetry) at `p`, `⟪p, p⟫ = -1`: `s_p(x) = -2⟪p, x⟫ p - x`. -/
def pointMirror (p x : Fin 3 → ℝ) : Fin 3 → ℝ := (-2 * mink p x) • p - x

/-- A line mirror preserves the Minkowski product ... -/
theorem mink_lineMirror (u x y : Fin 3 → ℝ) (hu : mink u u = 1) :
    mink (lineMirror u x) (lineMirror u y) = mink x y := by
  simp only [mink, lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination
    (4 * (-(u 0 * x 0) + u 1 * x 1 + u 2 * x 2) * (-(u 0 * y 0) + u 1 * y 1 + u 2 * y 2)) * hu

/-- ... and is an involution: `S_u² = 1`. -/
theorem lineMirror_sq (u x : Fin 3 → ℝ) (hu : mink u u = 1) :
    lineMirror u (lineMirror u x) = x := by
  ext i
  simp only [mink, lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (4 * (-(u 0 * x 0) + u 1 * x 1 + u 2 * x 2) * u i) * hu

/-- It fixes its mirror `u^⊥` ... -/
theorem lineMirror_fix (u x : Fin 3 → ℝ) (hx : mink u x = 0) : lineMirror u x = x := by
  simp [lineMirror, hx]

/-- ... and reverses its normal. -/
theorem lineMirror_normal (u : Fin 3 → ℝ) (hu : mink u u = 1) : lineMirror u u = -u := by
  ext i
  simp only [lineMirror, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

/-- A point mirror preserves the Minkowski product ... -/
theorem mink_pointMirror (p x y : Fin 3 → ℝ) (hp : mink p p = -1) :
    mink (pointMirror p x) (pointMirror p y) = mink x y := by
  simp only [mink, pointMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination
    (4 * (-(p 0 * x 0) + p 1 * x 1 + p 2 * x 2) * (-(p 0 * y 0) + p 1 * y 1 + p 2 * y 2)) * hp

/-- ... and is an involution: `s_p² = 1`. -/
theorem pointMirror_sq (p x : Fin 3 → ℝ) (hp : mink p p = -1) :
    pointMirror p (pointMirror p x) = x := by
  ext i
  simp only [mink, pointMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (4 * (-(p 0 * x 0) + p 1 * x 1 + p 2 * x 2) * p i) * hp

/-- It fixes `p` ... -/
theorem pointMirror_self (p : Fin 3 → ℝ) (hp : mink p p = -1) : pointMirror p p = p := by
  ext i
  simp only [pointMirror, hp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- ... and reverses every tangent vector at `p`: its differential at `p` is `-1`. -/
theorem pointMirror_tangent (p v : Fin 3 → ℝ) (hv : mink p v = 0) : pointMirror p v = -v := by
  simp [pointMirror, hv]

/-- The Lorentz boost of rapidity `η` along the first space axis: the translation of the
hyperbolic plane by the distance `η` along the geodesic `x₂ = 0`. -/
noncomputable def boostX (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cosh η, sinh η, 0; sinh η, cosh η, 0; 0, 0, 1]

theorem boostX_mulVec (η : ℝ) (x : Fin 3 → ℝ) :
    (boostX η).mulVec x = ![cosh η * x 0 + sinh η * x 1, sinh η * x 0 + cosh η * x 1, x 2] := by
  ext i
  fin_cases i <;> simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Two line mirrors with the common perpendicular `x₂ = 0`, at the distance `d` (their normals
`(0, 1, 0)` and `(sinh d, cosh d, 0)` have `⟪u, v⟫ = cosh d`): the boost of rapidity `2d`. -/
theorem lineMirror_lineMirror (d : ℝ) (x : Fin 3 → ℝ) :
    lineMirror ![sinh d, cosh d, 0] (lineMirror ![0, 1, 0] x)
      = (boostX (2 * d)).mulVec x := by
  rw [boostX_mulVec, cosh_two_mul, sinh_two_mul]
  ext i
  fin_cases i <;> simp [lineMirror, mink, vecHead, vecTail]
  · linear_combination (-(x 0)) * cosh_sq d
  · linear_combination (x 1) * cosh_sq d

/-- Two point mirrors at the distance `d`, at `(1, 0, 0)` and at `(cosh d, sinh d, 0)`: the same
boost of rapidity `2d`, the transvection along their geodesic. -/
theorem pointMirror_pointMirror (d : ℝ) (x : Fin 3 → ℝ) :
    pointMirror ![cosh d, sinh d, 0] (pointMirror ![1, 0, 0] x) = (boostX (2 * d)).mulVec x := by
  rw [boostX_mulVec, cosh_two_mul, sinh_two_mul]
  ext i
  fin_cases i <;> simp [pointMirror, mink, vecHead, vecTail]
  · linear_combination (x 0) * cosh_sq d
  · linear_combination (-(x 1)) * cosh_sq d

/-- A boost preserves the Minkowski product. -/
theorem mink_boostX (η : ℝ) (x y : Fin 3 → ℝ) :
    mink ((boostX η).mulVec x) ((boostX η).mulVec y) = mink x y := by
  simp only [boostX_mulVec, mink]
  simp
  linear_combination (x 1 * y 1 - x 0 * y 0) * cosh_sq η

/-- The mirror of a momentum kick `q`: `x ↦ x - 2 (⟪q, x⟫ / ⟪q, q⟫) q`. -/
noncomputable def kickMirror (q x : Fin 3 → ℝ) : Fin 3 → ℝ := x - (2 * mink q x / mink q q) • q

/-- Two momenta on the same mass shell, `⟪p₁, p₁⟫ = ⟪p₂, p₂⟫`, are exchanged by one mirror: the
one whose normal is the momentum transfer `q = p₂ - p₁`. -/
theorem massShell_mirror (p₁ p₂ : Fin 3 → ℝ) (h : mink p₁ p₁ = mink p₂ p₂)
    (hq : mink (p₂ - p₁) (p₂ - p₁) ≠ 0) : kickMirror (p₂ - p₁) p₁ = p₂ := by
  have h2 : 2 * mink (p₂ - p₁) p₁ = -mink (p₂ - p₁) (p₂ - p₁) := by
    simp only [mink, Pi.sub_apply] at *
    linear_combination -h
  ext i
  simp only [kickMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2]
  field_simp
  ring

/-- Two different momenta on the same sheet of a mass shell (`⟪p, p⟫ = -m²`, `m ≠ 0`, positive
energy) differ by a spacelike vector, so the mirror of `massShell_mirror` exists. -/
theorem massShell_spacelike (p₁ p₂ : Fin 3 → ℝ) (m : ℝ) (hm : m ≠ 0)
    (h₁ : mink p₁ p₁ = -m ^ 2) (h₂ : mink p₂ p₂ = -m ^ 2) (e₁ : 0 < p₁ 0) (e₂ : 0 < p₂ 0)
    (hne : p₁ ≠ p₂) : 0 < mink (p₂ - p₁) (p₂ - p₁) := by
  simp only [mink, Pi.sub_apply] at *
  -- the space parts differ: otherwise the energies agree as well
  have hs : p₁ 1 ≠ p₂ 1 ∨ p₁ 2 ≠ p₂ 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    apply hne
    have h0 : p₁ 0 = p₂ 0 := by
      have : p₁ 0 ^ 2 = p₂ 0 ^ 2 := by rw [c1, c2] at h₁; nlinarith
      nlinarith
    ext i
    fin_cases i <;> simp [h0, c1, c2]
  have hpos : 0 < (p₁ 1 - p₂ 1) ^ 2 + (p₁ 2 - p₂ 2) ^ 2 := by
    rcases hs with hs | hs
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
      positivity
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
      positivity
  have hm2 : 0 < m ^ 2 := by positivity
  -- reversed Cauchy–Schwarz: (p₁₀ p₂₀)² > (m² + p₁ · p₂)²
  have key : (m ^ 2 + p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) ^ 2 < (p₁ 0 * p₂ 0) ^ 2 := by
    have e : (p₁ 0 * p₂ 0) ^ 2 - (m ^ 2 + p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) ^ 2
        = m ^ 2 * ((p₁ 1 - p₂ 1) ^ 2 + (p₁ 2 - p₂ 2) ^ 2) + (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) ^ 2 := by
      have a1 : p₁ 0 ^ 2 = m ^ 2 + p₁ 1 ^ 2 + p₁ 2 ^ 2 := by linarith
      have a2 : p₂ 0 ^ 2 = m ^ 2 + p₂ 1 ^ 2 + p₂ 2 ^ 2 := by linarith
      rw [mul_pow, a1, a2]
      ring
    nlinarith [mul_pos hm2 hpos, sq_nonneg (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1)]
  have hlt : m ^ 2 + p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2 < p₁ 0 * p₂ 0 :=
    lt_of_pow_lt_pow_left₀ 2 (mul_pos e₁ e₂).le key
  nlinarith

/-- The unit normal of a spacelike vector `q`. -/
noncomputable def unitNormal (q : Fin 3 → ℝ) : Fin 3 → ℝ := (1 / √(mink q q)) • q

theorem mink_unitNormal (q : Fin 3 → ℝ) (hq : 0 < mink q q) :
    mink (unitNormal q) (unitNormal q) = 1 := by
  have hs : √(mink q q) ^ 2 = mink q q := sq_sqrt hq.le
  have hne : √(mink q q) ≠ 0 := (sqrt_pos.mpr hq).ne'
  have e : mink (unitNormal q) (unitNormal q) = mink q q / √(mink q q) ^ 2 := by
    simp only [mink, unitNormal, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [e, hs, div_self hq.ne']

/-- For a spacelike `q` the kick mirror is the line mirror with the unit normal `q / √⟪q, q⟫`. -/
theorem kickMirror_eq_lineMirror (q x : Fin 3 → ℝ) (hq : 0 < mink q q) :
    kickMirror q x = lineMirror (unitNormal q) x := by
  have hs : mink q q = √(mink q q) ^ 2 := (sq_sqrt hq.le).symm
  have hne : √(mink q q) ≠ 0 := (sqrt_pos.mpr hq).ne'
  have e : mink (unitNormal q) x = mink q x / √(mink q q) := by
    simp only [mink, unitNormal, Pi.smul_apply, smul_eq_mul]
    field_simp
  ext i
  simp only [kickMirror, lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  simp only [unitNormal, Pi.smul_apply, smul_eq_mul]
  generalize mink q x = c
  generalize √(mink q q) = s at hs hne ⊢
  rw [hs]
  field_simp

/-- The mirror of a momentum kick. Two different momenta on the same sheet of the mass shell
`⟪p, p⟫ = -m²` are exchanged by one line mirror of the hyperbolic plane: the one whose unit
normal is the normalized momentum transfer `(p₂ - p₁) / √⟪p₂ - p₁, p₂ - p₁⟫`. -/
theorem massShell_mirror_kick (p₁ p₂ : Fin 3 → ℝ) (m : ℝ) (hm : m ≠ 0)
    (h₁ : mink p₁ p₁ = -m ^ 2) (h₂ : mink p₂ p₂ = -m ^ 2) (e₁ : 0 < p₁ 0) (e₂ : 0 < p₂ 0)
    (hne : p₁ ≠ p₂) :
    mink (unitNormal (p₂ - p₁)) (unitNormal (p₂ - p₁)) = 1
      ∧ lineMirror (unitNormal (p₂ - p₁)) p₁ = p₂
      ∧ lineMirror (unitNormal (p₂ - p₁)) p₂ = p₁ := by
  have hq := massShell_spacelike p₁ p₂ m hm h₁ h₂ e₁ e₂ hne
  have hu := mink_unitNormal _ hq
  have h12 : lineMirror (unitNormal (p₂ - p₁)) p₁ = p₂ := by
    rw [← kickMirror_eq_lineMirror _ _ hq]
    exact massShell_mirror p₁ p₂ (h₁.trans h₂.symm) hq.ne'
  refine ⟨hu, h12, ?_⟩
  have h := lineMirror_sq (unitNormal (p₂ - p₁)) p₁ hu
  rwa [h12] at h

/-! ## Two mirrors change angles: aberration and Lobachevsky's angle of parallelism -/

theorem sin_arctan_eq (t : ℝ) : sin (arctan t) = t * cos (arctan t) := by
  have h := tan_arctan t
  rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos t).ne'] at h
  exact h

theorem cos_two_arctan (t : ℝ) : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [cos_two_mul, cos_sq_arctan]
  field_simp
  ring

theorem sin_two_arctan (t : ℝ) : sin (2 * arctan t) = 2 * t / (1 + t ^ 2) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [sin_two_mul, sin_arctan_eq, mul_assoc, mul_assoc, ← sq, cos_sq_arctan]
  field_simp

/-- Lobachevsky's angle of parallelism at the distance `x`, for the length constant `k = 1`
(Lučić, Theorem 34.6): `Π(x) = 2 arctan e^{-x}`. -/
noncomputable def lobachevsky (x : ℝ) : ℝ := 2 * arctan (exp (-x))

theorem tan_half_lobachevsky (x : ℝ) : tan (lobachevsky x / 2) = exp (-x) := by
  rw [lobachevsky, mul_div_cancel_left₀ _ (two_ne_zero), tan_arctan]

/-- Lobachevsky's function as kinematics: with the rapidity `x = artanh (v/c)`,
`cos Π(x) = tanh x = v/c` ... -/
theorem cos_lobachevsky (x : ℝ) : cos (lobachevsky x) = tanh x := by
  have hp : 0 < exp x := exp_pos x
  rw [lobachevsky, cos_two_arctan,
    tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  field_simp

/-- ... and `sin Π(x) = 1 / cosh x = 1/γ`. -/
theorem sin_lobachevsky (x : ℝ) : sin (lobachevsky x) = 1 / cosh x := by
  have hp : 0 < exp x := exp_pos x
  rw [lobachevsky, sin_two_arctan, cosh_eq, exp_neg]
  field_simp

/-- Lobachevsky's function decreases strictly (Lučić, Theorem 33.6, proved there without a
formula): a longer perpendicular has a smaller angle of parallelism ... -/
theorem lobachevsky_strictAnti : StrictAnti lobachevsky := by
  intro x y h
  have h1 : exp (-y) < exp (-x) := exp_lt_exp.mpr (by linarith)
  have h2 := arctan_strictMono h1
  simp only [lobachevsky]
  linarith

/-- ... from a right angle at the distance zero ... -/
theorem lobachevsky_zero : lobachevsky 0 = π / 2 := by
  rw [lobachevsky, neg_zero, exp_zero, arctan_one]
  ring

/-- ... toward zero as the distance grows ... -/
theorem tendsto_lobachevsky : Filter.Tendsto lobachevsky Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => arctan (exp (-x))) Filter.atTop (nhds (arctan 0)) :=
    (continuous_arctan.tendsto 0).comp tendsto_exp_neg_atTop_nhds_zero
  have h2 := h1.const_mul 2
  rw [arctan_zero, mul_zero] at h2
  exact h2

/-- ... which it never reaches. -/
theorem lobachevsky_pos (x : ℝ) : 0 < lobachevsky x := by
  have h := arctan_pos.mpr (exp_pos (-x))
  simp only [lobachevsky]
  linarith

/-- Aberration. For a vector `k` the number `k₂ / (k₀ + k₁)` is `tan (θ/2)` when
`k = (1, cos θ, sin θ)` is a light ray at the angle `θ` from the axis. The boost multiplies it by
`e^{-η}`: every ray turns toward the direction of the boost. -/
theorem aberration (η : ℝ) (k : Fin 3 → ℝ) :
    (boostX η).mulVec k 2 / ((boostX η).mulVec k 0 + (boostX η).mulVec k 1)
      = exp (-η) * (k 2 / (k 0 + k 1)) := by
  have h : cosh η * k 0 + sinh η * k 1 + (sinh η * k 0 + cosh η * k 1)
      = exp η * (k 0 + k 1) := by
    rw [← cosh_add_sinh]
    ring
  simp only [boostX_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [h, exp_neg, div_mul_eq_div_div, div_eq_inv_mul]
  ring

/-- The ray that leaves at a right angle, `(1, 0, 1)`, is carried by the boost to the ray at
Lobachevsky's angle `Π(η)`, with the frequency multiplied by `cosh η`. -/
theorem aberration_lobachevsky (η : ℝ) :
    (boostX η).mulVec ![1, 0, 1]
      = cosh η • ![1, cos (lobachevsky η), sin (lobachevsky η)] := by
  have hc : cosh η ≠ 0 := (cosh_pos η).ne'
  rw [boostX_mulVec, cos_lobachevsky, sin_lobachevsky, tanh_eq_sinh_div_cosh]
  ext i
  fin_cases i <;> simp <;> field_simp

/-! ## Two boosts leave a rotation: the Wigner angle is a triangle defect -/

/-- The boost of rapidity `η` along the second space axis. -/
noncomputable def boostY (η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cosh η, 0, sinh η; 0, 1, 0; sinh η, 0, cosh η]

theorem boostY_mulVec (η : ℝ) (x : Fin 3 → ℝ) :
    (boostY η).mulVec x = ![cosh η * x 0 + sinh η * x 2, x 1, sinh η * x 0 + cosh η * x 2] := by
  ext i
  fin_cases i <;> simp [boostY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The rotation of space by the angle `ω`; it fixes the time axis. -/
noncomputable def rotS (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, cos ω, -sin ω; 0, sin ω, cos ω]

/-- The pure boost (a symmetric Lorentz matrix) that carries the rest frame `(1, 0, 0)` to the
velocity `(γ, u₁, u₂)`, `γ² = 1 + u₁² + u₂²`. -/
noncomputable def pureBoost (γ u₁ u₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![γ, u₁, u₂;
     u₁, 1 + u₁ ^ 2 / (1 + γ), u₁ * u₂ / (1 + γ);
     u₂, u₁ * u₂ / (1 + γ), 1 + u₂ ^ 2 / (1 + γ)]

theorem pureBoost_transpose (γ u₁ u₂ : ℝ) : (pureBoost γ u₁ u₂)ᵀ = pureBoost γ u₁ u₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pureBoost]

theorem boostY_mul_boostX (η₁ η₂ : ℝ) :
    boostY η₂ * boostX η₁
      = !![cosh η₂ * cosh η₁, cosh η₂ * sinh η₁, sinh η₂;
           sinh η₁, cosh η₁, 0;
           sinh η₂ * cosh η₁, sinh η₂ * sinh η₁, cosh η₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boostY, boostX, Matrix.mul_apply, Fin.sum_univ_three]

/-- Two boosts along different axes are not a boost: their product is not symmetric. -/
theorem boostY_mul_boostX_not_symm (η₁ η₂ : ℝ) (h₁ : η₁ ≠ 0) (h₂ : η₂ ≠ 0) :
    (boostY η₂ * boostX η₁)ᵀ ≠ boostY η₂ * boostX η₁ := by
  intro h
  have h12 := congrFun (congrFun h 1) 2
  rw [boostY_mul_boostX] at h12
  simp at h12
  rcases h12 with h | h
  · exact h₂ h
  · exact h₁ h

/-- The Wigner angle of the boosts `η₁` (along `x`) and `η₂` (along `y`):
`tan (ω/2) = tanh (η₁/2) tanh (η₂/2)`. -/
noncomputable def wignerAngle (η₁ η₂ : ℝ) : ℝ := 2 * arctan (tanh (η₁ / 2) * tanh (η₂ / 2))

theorem tan_half_wignerAngle (η₁ η₂ : ℝ) :
    tan (wignerAngle η₁ η₂ / 2) = tanh (η₁ / 2) * tanh (η₂ / 2) := by
  rw [wignerAngle, mul_div_cancel_left₀ _ (two_ne_zero), tan_arctan]

theorem tanh_half (x : ℝ) : tanh (x / 2) = sinh x / (1 + cosh x) := by
  have hc : cosh (x / 2) ≠ 0 := (cosh_pos _).ne'
  have h1 : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
    rw [← sinh_two_mul]
    congr 1
    ring
  have h2 : 1 + cosh x = 2 * cosh (x / 2) ^ 2 := by
    have : cosh x = cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 := by
      rw [← cosh_two_mul]
      congr 1
      ring
    rw [this, sinh_sq]
    ring
  rw [tanh_eq_sinh_div_cosh, h1, h2]
  field_simp

theorem cos_wignerAngle (η₁ η₂ : ℝ) :
    cos (wignerAngle η₁ η₂) = (cosh η₁ + cosh η₂) / (1 + cosh η₁ * cosh η₂) := by
  have p1 : 0 < exp η₁ := exp_pos η₁
  have p2 : 0 < exp η₂ := exp_pos η₂
  rw [wignerAngle, cos_two_arctan, tanh_half, tanh_half]
  simp only [sinh_eq, cosh_eq, exp_neg]
  field_simp
  ring

theorem sin_wignerAngle (η₁ η₂ : ℝ) :
    sin (wignerAngle η₁ η₂) = sinh η₁ * sinh η₂ / (1 + cosh η₁ * cosh η₂) := by
  have p1 : 0 < exp η₁ := exp_pos η₁
  have p2 : 0 < exp η₂ := exp_pos η₂
  rw [wignerAngle, sin_two_arctan, tanh_half, tanh_half]
  simp only [sinh_eq, cosh_eq, exp_neg]
  field_simp
  ring

/-- The Wigner–Thomas decomposition: first the boost `η₁` along `x`, then the boost `η₂` along
`y`, equals the rotation by the Wigner angle followed by one pure boost. -/
theorem wigner_decomposition (η₁ η₂ : ℝ) :
    boostY η₂ * boostX η₁
      = pureBoost (cosh η₁ * cosh η₂) (sinh η₁) (cosh η₁ * sinh η₂)
        * rotS (wignerAngle η₁ η₂) := by
  have p1 : 0 < exp η₁ := exp_pos η₁
  have p2 : 0 < exp η₂ := exp_pos η₂
  rw [boostY_mul_boostX]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureBoost, rotS, Matrix.mul_apply, Fin.sum_univ_three, cos_wignerAngle,
      sin_wignerAngle] <;>
    simp only [sinh_eq, cosh_eq, exp_neg] <;>
    field_simp <;>
    ring

/-- The Wigner angle is the defect `π - (π/2 + A + B)` of the right triangle with the legs `a`
and `b`, whose acute angles are `A = arctan (tanh a / sinh b)` and
`B = arctan (tanh b / sinh a)`. -/
theorem wignerAngle_eq_defect (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    wignerAngle a b
      = π / 2 - arctan (tanh a / sinh b) - arctan (tanh b / sinh a) := by
  have sa : 0 < sinh a := sinh_pos_iff.mpr ha
  have sb : 0 < sinh b := sinh_pos_iff.mpr hb
  have ca : 0 < cosh a := cosh_pos a
  have cb : 0 < cosh b := cosh_pos b
  have ca1 : 1 < cosh a := one_lt_cosh.mpr ha.ne'
  have cb1 : 1 < cosh b := one_lt_cosh.mpr hb.ne'
  -- the tangent of the Wigner angle
  set T : ℝ := sinh a * sinh b / (cosh a + cosh b) with hT
  have hTpos : 0 < T := by positivity
  have hcos : 0 < cos (wignerAngle a b) := by
    rw [cos_wignerAngle]
    positivity
  have hrange : wignerAngle a b ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    have h1 := neg_pi_div_two_lt_arctan (tanh (a / 2) * tanh (b / 2))
    have h2 := arctan_lt_pi_div_two (tanh (a / 2) * tanh (b / 2))
    have h3 : (0 : ℝ) < arctan (tanh (a / 2) * tanh (b / 2)) := by
      rw [arctan_pos]
      have := tanh_half a
      have := tanh_half b
      rw [tanh_half, tanh_half]
      positivity
    have h4 : tanh (a / 2) * tanh (b / 2) < 1 := by
      have t1 := tanh_lt_one (a / 2)
      have t2 := tanh_lt_one (b / 2)
      have t3 : 0 < tanh (a / 2) := by rw [tanh_half]; positivity
      have t4 : 0 < tanh (b / 2) := by rw [tanh_half]; positivity
      nlinarith
    have h5 : arctan (tanh (a / 2) * tanh (b / 2)) < π / 4 := by
      rw [← arctan_one]
      exact arctan_strictMono h4
    constructor
    · unfold wignerAngle; linarith
    · unfold wignerAngle; linarith
  have hw : wignerAngle a b = arctan T := by
    rw [← arctan_tan hrange.1 hrange.2, tan_eq_sin_div_cos, sin_wignerAngle, cos_wignerAngle, hT]
    congr 1
    field_simp
  -- the two acute angles add up to `arctan (1 / T)`
  have hprod : tanh a / sinh b * (tanh b / sinh a) < 1 := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    have : sinh a / cosh a / sinh b * (sinh b / cosh b / sinh a) = 1 / (cosh a * cosh b) := by
      field_simp
    rw [this, div_lt_one (by positivity)]
    nlinarith
  have hsum : arctan (tanh a / sinh b) + arctan (tanh b / sinh a) = arctan (1 / T) := by
    rw [arctan_add hprod]
    congr 1
    rw [hT, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    have h1 := cosh_sq a
    have h2 := cosh_sq b
    have hden : cosh a * cosh b - 1 ≠ 0 := by nlinarith
    have hden2 : 1 - sinh a / cosh a / sinh b * (sinh b / cosh b / sinh a) ≠ 0 := by
      have : sinh a / cosh a / sinh b * (sinh b / cosh b / sinh a) = 1 / (cosh a * cosh b) := by
        field_simp
      rw [this]
      have : 1 / (cosh a * cosh b) < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith
      linarith
    field_simp
    nlinarith
  rw [hw, sub_sub, hsum, one_div, arctan_inv_of_pos hTpos]
  ring

/-- The area of the disc of radius `η` in the hyperbolic plane of curvature `-1`: the circle of
radius `u` has the length `2π sinh u`. For a circular orbit of rapidity `η` in velocity space
this is `2π (γ - 1)`, the Thomas rotation per orbit. -/
theorem cap_defect (η : ℝ) :
    ∫ u in (0 : ℝ)..η, 2 * π * sinh u = 2 * π * (cosh η - 1) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) η, HasDerivAt (fun u => 2 * π * cosh u) (2 * π * sinh x) x :=
    fun x _ => (hasDerivAt_cosh x).const_mul (2 * π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul continuous_sinh).intervalIntegrable _ _)]
  simp
  ring

/-! ## The horosphere: the isometries that fix a light ray are Euclidean translations -/

/-- The Minkowski product of `ℝ^{1,3}`. -/
def mink4 (x y : Fin 4 → ℝ) : ℝ := -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- The horosphere of `H³` through the point `(1, 0, 0, 0)`, centred at the ideal point of the
light ray `(1, 0, 0, -1)`, in its Euclidean coordinates `(a, b)`. -/
noncomputable def horo (a b : ℝ) : Fin 4 → ℝ :=
  ![1 + (a ^ 2 + b ^ 2) / 2, a, b, -((a ^ 2 + b ^ 2) / 2)]

/-- The null rotation (parabolic isometry) with the parameters `(a, b)`. -/
noncomputable def nullRot (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + (a ^ 2 + b ^ 2) / 2, a, b, (a ^ 2 + b ^ 2) / 2;
     a, 1, 0, a;
     b, 0, 1, b;
     -((a ^ 2 + b ^ 2) / 2), -a, -b, 1 - (a ^ 2 + b ^ 2) / 2]

/-- The horosphere lies on the hyperboloid ... -/
theorem horo_mem (a b : ℝ) : mink4 (horo a b) (horo a b) = -1 := by
  simp [mink4, horo]
  ring

/-- ... it is the level set `x₀ + x₃ = 1` (in momentum space: a surface of constant light-front
momentum `p⁺ = E/c + p_z`) ... -/
theorem horo_front (a b : ℝ) : horo a b 0 + horo a b 3 = 1 := by
  simp [horo]

/-- ... and its geometry is Euclidean (Lučić, Theorem 32.12): the Minkowski chord between two of
its points is their Euclidean distance in the coordinates `(a, b)`. -/
theorem horo_flat (a b a' b' : ℝ) :
    mink4 (horo a b - horo a' b') (horo a b - horo a' b') = (a - a') ^ 2 + (b - b') ^ 2 := by
  simp [mink4, horo]
  ring

theorem nullRot_mulVec (a b : ℝ) (x : Fin 4 → ℝ) :
    (nullRot a b).mulVec x
      = ![x 0 + a * x 1 + b * x 2 + (a ^ 2 + b ^ 2) / 2 * (x 0 + x 3),
          x 1 + a * (x 0 + x 3), x 2 + b * (x 0 + x 3),
          x 3 - a * x 1 - b * x 2 - (a ^ 2 + b ^ 2) / 2 * (x 0 + x 3)] := by
  ext i
  fin_cases i <;> simp [nullRot, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- A null rotation is a Lorentz transformation ... -/
theorem mink4_nullRot (a b : ℝ) (x y : Fin 4 → ℝ) :
    mink4 ((nullRot a b).mulVec x) ((nullRot a b).mulVec y) = mink4 x y := by
  simp only [nullRot_mulVec, mink4]
  simp
  ring

/-- ... that fixes the light ray ... -/
theorem nullRot_ray (a b : ℝ) : (nullRot a b).mulVec ![1, 0, 0, -1] = ![1, 0, 0, -1] := by
  rw [nullRot_mulVec]
  ext i
  fin_cases i <;> simp

/-- ... and moves the horosphere along itself as a translation of the Euclidean plane. -/
theorem nullRot_horo (a b a' b' : ℝ) :
    (nullRot a b).mulVec (horo a' b') = horo (a + a') (b + b') := by
  rw [nullRot_mulVec]
  ext i
  fin_cases i <;> simp [horo] <;> ring

/-- Null rotations compose as vectors add: the translations of Wigner's little group `E(2)`. -/
theorem nullRot_mul (a b a' b' : ℝ) :
    nullRot a b * nullRot a' b' = nullRot (a + a') (b + b') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nullRot, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-! ## The spin cover: `SU(1,1)` contains half the rapidities and half the Wigner angle -/

/-- A vector of `ℝ^{1,2}` as a `2 × 2` Hermitian matrix with equal diagonal entries; its
determinant is `x₀² - x₁² - x₂²`. -/
noncomputable def herm (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 0 : ℂ), x 1 + Complex.I * x 2; x 1 - Complex.I * x 2, (x 0 : ℂ)]

/-- The `SU(1,1)` matrix of the boost `η` along `x`: it contains `η/2`. -/
noncomputable def suX (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((cosh (η / 2) : ℝ) : ℂ), ((sinh (η / 2) : ℝ) : ℂ);
     ((sinh (η / 2) : ℝ) : ℂ), ((cosh (η / 2) : ℝ) : ℂ)]

/-- The `SU(1,1)` matrix of the boost `η` along `y`. -/
noncomputable def suY (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((cosh (η / 2) : ℝ) : ℂ), Complex.I * ((sinh (η / 2) : ℝ) : ℂ);
     -Complex.I * ((sinh (η / 2) : ℝ) : ℂ), ((cosh (η / 2) : ℝ) : ℂ)]

/-- `suX η` acts on `herm x` as the boost `boostX η` acts on `x`: the cover is two to one, and
the matrix contains half the rapidity. -/
theorem suX_cover (η : ℝ) (x : Fin 3 → ℝ) :
    suX η * herm x * (suX η)ᴴ = herm ((boostX η).mulVec x) := by
  have h1 : cosh η = cosh (η / 2) ^ 2 + sinh (η / 2) ^ 2 := by
    rw [← cosh_two_mul]; congr 1; ring
  have h2 : sinh η = 2 * sinh (η / 2) * cosh (η / 2) := by
    rw [← sinh_two_mul]; congr 1; ring
  have h3 := cosh_sq (η / 2)
  rw [boostX_mulVec, h1, h2]
  unfold suX
  generalize cosh (η / 2) = c at h3 ⊢
  generalize sinh (η / 2) = s at h3 ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp [← Complex.ofReal_pow] <;>
    first | ring1 | linear_combination (x 2) * h3 | linear_combination (-(x 2)) * h3

theorem suY_cover (η : ℝ) (x : Fin 3 → ℝ) :
    suY η * herm x * (suY η)ᴴ = herm ((boostY η).mulVec x) := by
  have h1 : cosh η = cosh (η / 2) ^ 2 + sinh (η / 2) ^ 2 := by
    rw [← cosh_two_mul]; congr 1; ring
  have h2 : sinh η = 2 * sinh (η / 2) * cosh (η / 2) := by
    rw [← sinh_two_mul]; congr 1; ring
  have h3 := cosh_sq (η / 2)
  rw [boostY_mulVec, h1, h2]
  unfold suY
  generalize cosh (η / 2) = c at h3 ⊢
  generalize sinh (η / 2) = s at h3 ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp [← Complex.ofReal_pow] <;>
    first | ring1 | linear_combination (x 1) * h3

/-- The spinor sees half the Wigner angle: the diagonal entry of the product of the two `SU(1,1)`
boosts, `cosh (η₁/2) cosh (η₂/2) + i sinh (η₁/2) sinh (η₂/2)`, has the argument `ω/2`. -/
theorem su11_arg (η₁ η₂ : ℝ) :
    Complex.arg ((suY η₂ * suX η₁) 0 0) = wignerAngle η₁ η₂ / 2 := by
  have c1 : 0 < cosh (η₁ / 2) := cosh_pos _
  have c2 : 0 < cosh (η₂ / 2) := cosh_pos _
  have hs : sinh (η₁ / 2) * sinh (η₂ / 2)
      = cosh (η₁ / 2) * cosh (η₂ / 2) * (tanh (η₁ / 2) * tanh (η₂ / 2)) := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  have hw : wignerAngle η₁ η₂ / 2 = arctan (tanh (η₁ / 2) * tanh (η₂ / 2)) := by
    unfold wignerAngle; ring
  rw [hw]
  unfold suY suX
  generalize tanh (η₁ / 2) * tanh (η₂ / 2) = t at hs ⊢
  generalize cosh (η₁ / 2) = a₁ at c1 hs ⊢
  generalize cosh (η₂ / 2) = a₂ at c2 hs ⊢
  generalize sinh (η₁ / 2) = b₁ at hs ⊢
  generalize sinh (η₂ / 2) = b₂ at hs ⊢
  have hca : 0 < cos (arctan t) := cos_arctan_pos t
  have hsin : sin (arctan t) = t * cos (arctan t) := sin_arctan_eq t
  have hrange : arctan t ∈ Set.Ioc (-π) π := by
    constructor
    · linarith [neg_pi_div_two_lt_arctan t, pi_pos]
    · linarith [arctan_lt_pi_div_two t, pi_pos]
  generalize arctan t = θ at hca hsin hrange ⊢
  have key : ∀ c s : ℝ, 0 < c → s = t * c →
      (!![(a₂ : ℂ), Complex.I * (b₂ : ℂ); -Complex.I * (b₂ : ℂ), (a₂ : ℂ)]
        * !![(a₁ : ℂ), (b₁ : ℂ); (b₁ : ℂ), (a₁ : ℂ)]) 0 0
      = ((a₁ * a₂ / c : ℝ) : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I) := by
    intro c s hc hsc
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    apply Complex.ext
    · simp
      field_simp
    · simp
      rw [hsc, mul_comm b₂ b₁, hs]
      field_simp
  have hval := key (cos θ) (sin θ) hca hsin
  rw [Complex.ofReal_cos, Complex.ofReal_sin] at hval
  rw [hval, Complex.arg_mul_cos_add_sin_mul_I (by positivity) hrange]

/-! ## Bogoliubov transformations: a boost creates pairs -/

/-- The Bogoliubov matrix of `b = cosh r · a + sinh r · a†`: the boost of rapidity `r` in the
plane `ℝ^{1,1}` of the coefficients. -/
noncomputable def bogoliubov (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh r, sinh r; sinh r, cosh r]

/-- The form `diag(1, -1)`: `u² - v² = 1` keeps the commutator `[b, b†] = 1`. -/
def formJ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem bogoliubov_formJ (r : ℝ) : bogoliubov r * formJ * (bogoliubov r)ᵀ = formJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bogoliubov, formJ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [cosh_sq r]

/-- The mirror of `ℝ^{1,1}` that fixes the point `(cosh d, sinh d)` of the hyperbola: the
hyperbolic twin of the reflection matrix `Reflections.reflMat`. -/
noncomputable def hypMirror (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cosh (2 * d), -sinh (2 * d); sinh (2 * d), -cosh (2 * d)]

theorem hypMirror_sq (d : ℝ) : hypMirror d * hypMirror d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hypMirror, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [cosh_sq (2 * d)]

theorem hypMirror_formJ (d : ℝ) : hypMirror d * formJ * (hypMirror d)ᵀ = formJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hypMirror, formJ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [cosh_sq (2 * d)]

/-- Two hyperbolic mirrors at the distance `b - a` make the boost of rapidity `2 (b - a)`. -/
theorem hypMirror_mul (a b : ℝ) : hypMirror b * hypMirror a = bogoliubov (2 * (b - a)) := by
  rw [show 2 * (b - a) = 2 * b - 2 * a by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hypMirror, bogoliubov, Matrix.mul_apply, Fin.sum_univ_two, cosh_sub, sinh_sub] <;>
    ring

/-- The Bogoliubov matrix is a product of two mirrors, at the distance `r/2`. -/
theorem bogoliubov_two_mirrors (r : ℝ) :
    hypMirror (r / 2) * hypMirror 0 = bogoliubov r := by
  rw [hypMirror_mul]
  congr 1
  ring

section Fock

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The Bogoliubov pair `b = cosh r · a + sinh r · a†`, `b† = cosh r · a† + sinh r · a` obeys the
same commutation relation as `a`, `a†`. -/
theorem bogoliubov_ccr (a ad : A) (h : a * ad - ad * a = 1) (r : ℝ) :
    (cosh r • a + sinh r • ad) * (cosh r • ad + sinh r • a)
      - (cosh r • ad + sinh r • a) * (cosh r • a + sinh r • ad) = 1 := by
  have key : (cosh r • a + sinh r • ad) * (cosh r • ad + sinh r • a)
      - (cosh r • ad + sinh r • a) * (cosh r • a + sinh r • ad)
      = (cosh r ^ 2 - sinh r ^ 2) • (a * ad - ad * a) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub]
    module
  rw [key, h, cosh_sq]
  simp

/-- A boost creates quanta. Let `vac` be the expectation in a state that `a` annihilates: it
vanishes on every `x * a` and on every `a† * x`. Then the expected number of `b`-quanta,
`vac (b† b)`, is `sinh² r`. -/
theorem bogoliubov_number (a ad : A) (h : a * ad - ad * a = 1)
    (vac : A →ₗ[ℝ] ℝ) (h1 : vac 1 = 1) (ha : ∀ x, vac (x * a) = 0)
    (had : ∀ x, vac (ad * x) = 0) (r : ℝ) :
    vac ((cosh r • ad + sinh r • a) * (cosh r • a + sinh r • ad)) = sinh r ^ 2 := by
  have key : (cosh r • ad + sinh r • a) * (cosh r • a + sinh r • ad)
      = (cosh r ^ 2) • (ad * a) + (cosh r * sinh r) • (ad * ad) + (sinh r * cosh r) • (a * a)
        + (sinh r ^ 2) • (a * ad) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  have h' : a * ad = ad * a + 1 := by
    rw [← h]
    abel
  rw [key]
  simp only [map_add, map_smul, smul_eq_mul, ha, had, h', h1]
  ring

end Fock

/-- For `r ≠ 0` the number of created quanta is positive. -/
theorem sinh_sq_pos {r : ℝ} (hr : r ≠ 0) : 0 < sinh r ^ 2 :=
  sq_pos_of_ne_zero (by simpa using hr)

/-! ### A model: the Bargmann–Fock picture on polynomials -/

open Polynomial in
/-- The annihilation operator on polynomials: `a = d/dX`. -/
noncomputable def aOp : Module.End ℝ ℝ[X] := Polynomial.derivative

open Polynomial in
/-- The creation operator on polynomials: `a† = X ·`. -/
noncomputable def adOp : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ (X : ℝ[X])

open Polynomial in
/-- The vacuum is the constant polynomial `1`, and the vacuum expectation of an operator `T` is
the constant coefficient of `T 1`. -/
noncomputable def vacExp : Module.End ℝ ℝ[X] →ₗ[ℝ] ℝ :=
  (Polynomial.lcoeff ℝ 0) ∘ₗ (LinearMap.applyₗ (1 : ℝ[X]))

theorem fock_ccr : aOp * adOp - adOp * aOp = 1 := by
  refine LinearMap.ext fun p => ?_
  simp [aOp, adOp, Polynomial.derivative_mul]

theorem fock_vac_one : vacExp 1 = 1 := by
  simp [vacExp]

theorem fock_vac_a (x : Module.End ℝ (Polynomial ℝ)) : vacExp (x * aOp) = 0 := by
  simp [vacExp, aOp]

theorem fock_vac_ad (x : Module.End ℝ (Polynomial ℝ)) : vacExp (adOp * x) = 0 := by
  simp [vacExp, adOp]

/-- In the Bargmann–Fock model the Bogoliubov vacuum contains `sinh² r` quanta. -/
theorem fock_number (r : ℝ) :
    vacExp ((cosh r • adOp + sinh r • aOp) * (cosh r • aOp + sinh r • adOp)) = sinh r ^ 2 :=
  bogoliubov_number aOp adOp fock_ccr vacExp fock_vac_one fock_vac_a fock_vac_ad r

/-! ## A measurement filter is a boost of the Bloch vector -/

/-- Twice a real density matrix: `v₀ + v₁ σ_z + v₂ σ_x`; for a state `v₀ = 1` and `(v₁, v₂)` is the
Bloch vector. -/
def blochMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![v 0 + v 1, v 2; v 2, v 0 - v 1]

/-- The measurement filter `diag (e^{η/2}, e^{-η/2})`. -/
noncomputable def filterMat (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp (η / 2), 0; 0, exp (-(η / 2))]

/-- The filter `ρ ↦ A ρ Aᵀ` acts on the vector `(v₀, v₁, v₂)` as the boost of rapidity `η`. -/
theorem filter_boost (η : ℝ) (v : Fin 3 → ℝ) :
    filterMat η * blochMat v * (filterMat η)ᵀ = blochMat ((boostX η).mulVec v) := by
  have h1 : exp (η / 2) * exp (η / 2) = cosh η + sinh η := by
    rw [← exp_add, cosh_add_sinh]; congr 1; ring
  have h2 : exp (-(η / 2)) * exp (-(η / 2)) = cosh η - sinh η := by
    rw [← exp_add, cosh_sub_sinh]; congr 1; ring
  have h3 : exp (η / 2) * exp (-(η / 2)) = 1 := by
    rw [← exp_add]; simp
  rw [boostX_mulVec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [filterMat, blochMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (v 0 + v 1) * h1
  · linear_combination (v 2) * h3
  · linear_combination (v 2) * h3
  · linear_combination (v 0 - v 1) * h2

/-- After the filter and the normalization, the Bloch vector `(z, x)` becomes
`((sinh η + cosh η z) / N, x / N)` with `N = cosh η + sinh η z`, and its defect of purity
`1 - z² - x²` is divided by `N²`: the state moves toward the boundary of the ball. -/
theorem filter_purity (η z x : ℝ) (h : cosh η + sinh η * z ≠ 0) :
    1 - ((sinh η + cosh η * z) / (cosh η + sinh η * z)) ^ 2 - (x / (cosh η + sinh η * z)) ^ 2
      = (1 - z ^ 2 - x ^ 2) / (cosh η + sinh η * z) ^ 2 := by
  field_simp
  linear_combination (1 - z ^ 2) * cosh_sq η

/-! ## Born–Oppenheimer: a projection is a mirror, two nearby mirrors are Kato's transport -/

section Kato

variable {R : Type*} [Ring R]

/-- A projection `P` (`P² = P`) defines the mirror `S = 2P - 1`: `S² = 1`. -/
theorem mirror_sq (P : R) (hP : P * P = P) : (2 * P - 1) * (2 * P - 1) = 1 := by
  linear_combination (norm := noncomm_ring) (4 : R) * hP

/-- For a self-adjoint projection Mathlib already has the mirror: `2P - 1` is unitary. -/
theorem mirror_unitary {S : Type*} [Ring S] [StarRing S] {P : S} (hP : IsStarProjection P) :
    2 * P - 1 ∈ unitary S :=
  hP.two_mul_sub_one_mem_unitary

/-- The bridge to Kato: if `P' P + P P' = P'` (the derivative of `P² = P`), then the velocity
`2P' (2P - 1)` of the pair of mirrors is twice the commutator `[P', P]`. -/
theorem kato_bridge (P P' : R) (h : P' * P + P * P' = P') :
    2 * P' * (2 * P - 1) = 2 * (P' * P - P * P') := by
  linear_combination (norm := noncomm_ring) (2 : R) * h

/-- The velocity of a projection is off-diagonal: `P P' P = 0`. -/
theorem proj_deriv_offdiag (P P' : R) (hP : P * P = P) (h : P' * P + P * P' = P') :
    P * P' * P = 0 := by
  have h1 : P * (P' * P + P * P') * P = P * P' * P := by rw [h]
  have h2 : P * (P' * P + P * P') * P = P * P' * P + P * P' * P := by
    calc P * (P' * P + P * P') * P = P * P' * (P * P) + (P * P) * P' * P := by noncomm_ring
      _ = P * P' * P + P * P' * P := by rw [hP]
  rw [h2] at h1
  exact add_eq_right.mp h1

/-- Kato's generator `K = [P', P]` moves the projection: `[K, P] = P'`. -/
theorem kato_intertwine (P P' : R) (hP : P * P = P) (h : P' * P + P * P' = P') :
    (P' * P - P * P') * P - P * (P' * P - P * P') = P' := by
  have h0 := proj_deriv_offdiag P P' hP h
  calc (P' * P - P * P') * P - P * (P' * P - P * P')
      = P' * (P * P) + (P * P) * P' - (P * P' * P + P * P' * P) := by noncomm_ring
    _ = P' * P + P * P' := by rw [hP, h0]; simp
    _ = P' := h

/-- Kato's generator anticommutes with the mirror `S = 2P - 1`: it only connects the two
eigenspaces of the mirror. -/
theorem kato_anticomm (P P' : R) (hP : P * P = P) (h : P' * P + P * P' = P') :
    (P' * P - P * P') * (2 * P - 1) + (2 * P - 1) * (P' * P - P * P') = 0 := by
  have h0 := proj_deriv_offdiag P P' hP h
  calc (P' * P - P * P') * (2 * P - 1) + (2 * P - 1) * (P' * P - P * P')
      = 2 * (P' * (P * P)) - 2 * ((P * P) * P') - (P' * P - P * P') - (P' * P - P * P') := by
        noncomm_ring
    _ = 0 := by rw [hP]; noncomm_ring

end Kato

section MovingMirror

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A moving projection: differentiating `P(s)² = P(s)` gives `P' P + P P' = P'`. -/
theorem deriv_projection (P : ℝ → A) (P' : A) (t : ℝ) (hP : ∀ s, P s * P s = P s)
    (hd : HasDerivAt P P' t) : P' * P t + P t * P' = P' := by
  have h := hd.mul hd
  have h2 : P * P = P := funext hP
  rw [h2] at h
  exact h.unique hd

/-- Two nearby mirrors. For a moving projection `P(s)` with the mirrors `S(s) = 2P(s) - 1`, the
velocity of the pair `S(s) S(t)` at `s = t` is twice Kato's generator `[P', P]`. -/
theorem kato_generator (P : ℝ → A) (P' : A) (t : ℝ) (hP : ∀ s, P s * P s = P s)
    (hd : HasDerivAt P P' t) :
    HasDerivAt (fun s => (2 * P s - 1) * (2 * P t - 1)) (2 * (P' * P t - P t * P')) t := by
  have h1 : HasDerivAt (fun s => 2 * P s - 1) (2 * P') t := (hd.const_mul (2 : A)).sub_const 1
  have h2 := h1.mul_const (2 * P t - 1)
  rw [kato_bridge (P t) P' (deriv_projection P P' t hP hd)] at h2
  exact h2

end MovingMirror

/-! ## A conical intersection is a circle of mirrors -/

/-- The normalized Hamiltonian of a conical intersection at the angle `θ` around the cone,
`cos θ σ_z + sin θ σ_x`: the mirror of the plane in the line at the angle `θ/2`. -/
noncomputable def coneMirror (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos θ, sin θ; sin θ, -cos θ]

/-- The rotation of the plane by the angle `t`. -/
noncomputable def rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos t, -sin t; sin t, cos t]

theorem coneMirror_sq (θ : ℝ) : coneMirror θ * coneMirror θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coneMirror, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [sin_sq_add_cos_sq θ]

/-- The upper state at the angle `θ` is `(cos (θ/2), sin (θ/2))` ... -/
theorem coneMirror_upper (θ : ℝ) :
    (coneMirror θ).mulVec ![cos (θ / 2), sin (θ / 2)] = ![cos (θ / 2), sin (θ / 2)] := by
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have h1 := sin_sq_add_cos_sq (θ / 2)
  ext i
  fin_cases i
  · simp [coneMirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc, hs]
    linear_combination (2 * cos (θ / 2)) * h1
  · simp [coneMirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc, hs]
    ring

/-- ... and the lower state is `(-sin (θ/2), cos (θ/2))`: the eigenvectors turn by half the
angle. -/
theorem coneMirror_lower (θ : ℝ) :
    (coneMirror θ).mulVec ![-sin (θ / 2), cos (θ / 2)] = -![-sin (θ / 2), cos (θ / 2)] := by
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have h1 := sin_sq_add_cos_sq (θ / 2)
  ext i
  fin_cases i
  · simp [coneMirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc, hs]
    ring
  · simp [coneMirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc, hs]
    linear_combination (-2 * cos (θ / 2)) * h1

/-- Two mirrors of the cone, at the angles `α` and `β`, make the rotation by `β - α`. -/
theorem coneMirror_mul (α β : ℝ) : coneMirror β * coneMirror α = rot (β - α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coneMirror, rot, Matrix.mul_apply, Fin.sum_univ_two, cos_sub, sin_sub] <;>
    ring

/-- Transport along the cone: the mirror at the midpoint times the mirror at the start is the
rotation by half the angle travelled ... -/
theorem cone_transport (θ₁ θ₂ : ℝ) :
    coneMirror ((θ₁ + θ₂) / 2) * coneMirror θ₁ = rot ((θ₂ - θ₁) / 2) := by
  rw [coneMirror_mul]
  congr 1
  ring

/-- ... and it carries the upper state at `θ₁` to the upper state at `θ₂`. -/
theorem cone_transport_upper (θ₁ θ₂ : ℝ) :
    (rot ((θ₂ - θ₁) / 2)).mulVec ![cos (θ₁ / 2), sin (θ₁ / 2)] = ![cos (θ₂ / 2), sin (θ₂ / 2)] := by
  have hc : cos (θ₂ / 2) = cos ((θ₂ - θ₁) / 2 + θ₁ / 2) := by congr 1; ring
  have hs : sin (θ₂ / 2) = sin ((θ₂ - θ₁) / 2 + θ₁ / 2) := by congr 1; ring
  ext i
  fin_cases i
  · simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hc, cos_add]
    ring
  · simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hs, sin_add]

/-- A sudden jump of the mirror from the angle `θ₁` to `θ₂`: the old upper state has the amplitude
`cos ((θ₂ - θ₁)/2)` on the new upper state ... -/
theorem cone_overlap_upper (θ₁ θ₂ : ℝ) :
    ![cos (θ₁ / 2), sin (θ₁ / 2)] ⬝ᵥ ![cos (θ₂ / 2), sin (θ₂ / 2)] = cos ((θ₂ - θ₁) / 2) := by
  rw [show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, cos_sub]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- ... and `-sin ((θ₂ - θ₁)/2)` on the new lower state: the probability of a jump to the other
sheet is `sin² ((θ₂ - θ₁)/2)`, the circular twin of `sinh² r`. -/
theorem cone_overlap_lower (θ₁ θ₂ : ℝ) :
    ![cos (θ₁ / 2), sin (θ₁ / 2)] ⬝ᵥ ![-sin (θ₂ / 2), cos (θ₂ / 2)] = -sin ((θ₂ - θ₁) / 2) := by
  rw [show (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 by ring, sin_sub]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Halfway around the cone the mirror is the same mirror with the opposite sign: the two
sheets have changed places. -/
theorem coneMirror_add_pi (θ : ℝ) : coneMirror (θ + π) = -coneMirror θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coneMirror]

/-- One lap around the cone: the pair of mirrors at the angles `0` and `π` is `-1`. -/
theorem cone_lap : coneMirror π * coneMirror 0 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coneMirror, Matrix.mul_apply, Fin.sum_univ_two]

/-- The sign of Longuet-Higgins: after one lap, `θ ↦ θ + 2π`, the real eigenvector has changed
its sign. -/
theorem longuetHiggins_sign (θ : ℝ) :
    ![cos ((θ + 2 * π) / 2), sin ((θ + 2 * π) / 2)] = -![cos (θ / 2), sin (θ / 2)] := by
  have h : (θ + 2 * π) / 2 = θ / 2 + π := by ring
  ext i
  fin_cases i <;> simp [h, cos_add_pi, sin_add_pi]

end HyperbolicQuantum
