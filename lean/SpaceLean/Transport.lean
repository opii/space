import Mathlib

/-!
# Count the mirrors: spin, parallel transport, Lie dragging and the Riemann tensor (lesson `mirrors_transport_lie_riemann`)

One mirror reverses, two mirrors move. Two point reflections of a line compose to a translation
by twice their distance, and on wave functions the pair is the operator `ψ(x) ↦ ψ(x - d)`, whose
eigenfunctions are the plane waves (momentum is the generator of a pair of point mirrors). On the
unit sphere the point reflection at `p` is `S(p) = 2ppᵀ - 1`, the half-turn about the axis `p`; two
of them make the rotation by twice their angle, the transvection whose differential is parallel
transport along the great circle.

Point mirrors also obey the quandle law `s_x s_y s_x = s_{s_x(y)}`.

Four mirrors, two motions done in two orders, measure curvature: parallel transport around a
latitude of colatitude `θ` turns by `-2π cos θ` against the latitude frame, i.e. by the cap area
`2π (1 - cos θ)`, and two magnetic translations commute only up to the phase of the enclosed flux.

The rotation fields `x ↦ a × x` (the Killing fields of the sphere) have Lie brackets
`[V_a, V_b] = -V_{a × b}` in Mathlib's convention `[V, W] = DW·V - DV·W`. The model curvature
tensor `R(X, Y)Z = K (⟪Y, Z⟫ X - ⟪X, Z⟫ Y)` is preserved by isometries, satisfies Bianchi's
identity and has sectional curvature `K`; and an invariant tensor with five slots (like `∇R`)
dies under the point reflection `-1`.
-/

open Real Matrix
open scoped InnerProductSpace

namespace Transport

/-! ## Two point mirrors make a translation -/

/-- Two point reflections (Mathlib's `Equiv.pointReflection`) in an additive group: first at `a`,
then at `b`. The result is the translation by `2 (b - a)`. -/
theorem pointRefl_comp {G : Type*} [AddCommGroup G] (a b x : G) :
    Equiv.pointReflection b (Equiv.pointReflection a x)
      = x + 2 • (b - a) := by
  simp only [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, two_nsmul]
  abel

/-- A mirror seen in a mirror is the mirror at the image point: `s_x ∘ s_y ∘ s_x = s_{s_x(y)}`.
This is the self-distributive (quandle) law of point mirrors. -/
theorem pointRefl_conj {G : Type*} [AddCommGroup G] (x y z : G) :
    Equiv.pointReflection x (Equiv.pointReflection y (Equiv.pointReflection x z))
      = Equiv.pointReflection (Equiv.pointReflection x y) z := by
  simp only [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
  abel

/-- The same on wave functions: the parity operators `(P_a ψ)(x) = ψ(2a - x)` compose as
`P_b P_a ψ = ψ(· - 2(b - a))`, the translation of `ψ` by `2 (b - a)`. -/
theorem parity_comp (ψ : ℝ → ℂ) (a b : ℝ) :
    (fun x => (fun y => ψ (2 * a - y)) (2 * b - x)) = fun x => ψ (x - 2 * (b - a)) := by
  funext x
  show ψ (2 * a - (2 * b - x)) = ψ (x - 2 * (b - a))
  congr 1
  ring

/-- A plane wave `e^{ikx}` is an eigenfunction of the pair `P_b P_a`, with eigenvalue `e^{-ikd}`,
`d = 2 (b - a)`: the momentum `ħk` generates the pair of point mirrors. -/
theorem planeWave_pair (k a b x : ℝ) :
    Complex.exp (Complex.I * k * (2 * a - (2 * b - x)))
      = Complex.exp (-(Complex.I * k * (2 * (b - a)))) * Complex.exp (Complex.I * k * x) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-! ## Two point mirrors on the sphere make a transvection -/

/-- The point reflection (geodesic symmetry) of the unit sphere at `p`: the matrix `2ppᵀ - 1`,
i.e. `x ↦ 2 (p ⬝ x) p - x`, the half-turn about the axis `p`. -/
def sphereRefl (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => 2 * p i * p j - if i = j then 1 else 0

theorem sphereRefl_mulVec (p v : Fin 3 → ℝ) :
    (sphereRefl p).mulVec v = (2 * (p ⬝ᵥ v)) • p - v := by
  ext i
  fin_cases i <;> simp [sphereRefl, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `S(p)` fixes the unit vector `p` ... -/
theorem sphereRefl_self (p : Fin 3 → ℝ) (hp : p ⬝ᵥ p = 1) : (sphereRefl p).mulVec p = p := by
  rw [sphereRefl_mulVec, hp]
  module

/-- ... and reverses every tangent vector at `p`: its differential at `p` is `-1`. -/
theorem sphereRefl_tangent (p v : Fin 3 → ℝ) (hv : p ⬝ᵥ v = 0) :
    (sphereRefl p).mulVec v = -v := by
  rw [sphereRefl_mulVec, hv]
  simp

/-- The rotation by the angle `θ` about the third axis. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1]

/-- Point mirrors at `p = e₁` and at `q = (cos t, sin t, 0)`, at the angle `t`: first `S(p)`,
then `S(q)`. The product is the rotation by `2t` about `p × q = e₃`. -/
theorem sphereRefl_mul (t : ℝ) :
    sphereRefl ![cos t, sin t, 0] * sphereRefl ![1, 0, 0] = rotZ (2 * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphereRefl, rotZ, Matrix.mul_apply, Fin.sum_univ_three, cos_two_mul, sin_two_mul] <;>
    nlinarith [sin_sq_add_cos_sq t]

/-- The transvection `S(q) S(p)` moves `e₁ = γ(0)` to `γ(2t)` on the great circle
`γ(s) = (cos s, sin s, 0)`, carries the tangent `e₂ = γ'(0)` to `γ'(2t)` and fixes the other
tangent vector `e₃`: it is parallel transport along the great circle. -/
theorem transvection_tangent (t : ℝ) :
    (rotZ (2 * t)).mulVec ![1, 0, 0] = ![cos (2 * t), sin (2 * t), 0] ∧
    (rotZ (2 * t)).mulVec ![0, 1, 0] = ![-sin (2 * t), cos (2 * t), 0] ∧
    (rotZ (2 * t)).mulVec ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## Four mirrors make curvature: holonomy -/

/-- Parallel transport along the latitude of colatitude `θ`, in the orthonormal frame
`(e_θ, e_φ)` (south, east) and with the longitude `s` as parameter, obeys `a' = cos θ · b`,
`b' = -cos θ · a`. The vector `(a, b) = (sin (s cos θ), cos (s cos θ))`, which starts as `e_φ`
along the latitude, solves it: it turns against the frame at the rate `cos θ`. -/
theorem latitude_transport (θ s : ℝ) :
    HasDerivAt (fun s => sin (cos θ * s)) (cos θ * cos (cos θ * s)) s ∧
    HasDerivAt (fun s => cos (cos θ * s)) (-cos θ * sin (cos θ * s)) s := by
  have h1 : HasDerivAt (fun s => cos θ * s) (cos θ) s := by
    simpa using (hasDerivAt_id s).const_mul (cos θ)
  constructor
  · exact ((hasDerivAt_sin (cos θ * s)).comp s h1).congr_deriv (by ring)
  · exact ((hasDerivAt_cos (cos θ * s)).comp s h1).congr_deriv (by ring)

/-- Transport keeps the length: `a² + b² = 1` along the way. -/
theorem latitude_norm (θ s : ℝ) : sin (cos θ * s) ^ 2 + cos (cos θ * s) ^ 2 = 1 :=
  sin_sq_add_cos_sq _

/-- The area of the cap of colatitude `θ` on the unit sphere: the circles of colatitude `u` have
length `2π sin u`, and they add up to `2π (1 - cos θ)`. -/
theorem cap_area (θ : ℝ) : ∫ u in (0 : ℝ)..θ, 2 * π * sin u = 2 * π * (1 - cos θ) := by
  simp [integral_sin]

/-- After one loop (`s = 2π`) the transported vector has turned by `-2π cos θ` against the frame,
the same rotation as `2π - 2π cos θ`: the holonomy angle is the area of the cap. -/
theorem holonomy_eq_cap_area (θ : ℝ) :
    2 * π - 2 * π * cos θ = ∫ u in (0 : ℝ)..θ, 2 * π * sin u := by
  rw [cap_area]
  ring

/-! ## Magnetic translations: the loop of four translations is the flux -/

/-- The magnetic translation group in a uniform field `B` (the Heisenberg group): a translation
`a ∈ ℝ²` together with a phase `s`, counted in units of `ħ/q`. -/
noncomputable def hmul (B : ℝ) (g h : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (g.1 + h.1, g.2 + h.2 + B / 2 * (g.1.1 * h.1.2 - g.1.2 * h.1.1))

/-- The inverse of `(a, s)` is `(-a, -s)`. -/
def hinv (g : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (-g.1, -g.2)

theorem hmul_assoc (B : ℝ) (g h k : (ℝ × ℝ) × ℝ) :
    hmul B (hmul B g h) k = hmul B g (hmul B h k) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp only [hmul, Prod.fst_add, Prod.snd_add] <;> ring

theorem hmul_hinv (B : ℝ) (g : (ℝ × ℝ) × ℝ) : hmul B g (hinv g) = ((0, 0), 0) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp only [hmul, hinv, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- The group commutator of the translations by `a` and by `b`: first `-b`, then `-a`, then `b`,
then `a`. Only a phase is left, the field times the signed area `a × b`: the flux through the
parallelogram. -/
theorem magnetic_commutator (B : ℝ) (a b : ℝ × ℝ) :
    hmul B (hmul B (hmul B (a, 0) (b, 0)) (hinv (a, 0))) (hinv (b, 0))
      = ((0, 0), B * (a.1 * b.2 - a.2 * b.1)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp only [hmul, hinv, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- The magnetic translation by `a` on wave functions in the symmetric gauge `A = (B/2)(-y, x)`,
written with `c = qB/(2ħ)`: `(T_a ψ)(r) = e^{i c (a × r)} ψ(r - a)`, `a × r = a₁ r₂ - a₂ r₁`. -/
noncomputable def magTrans (c : ℝ) (a : ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * c * (a.1 * r.2 - a.2 * r.1)) * ψ (r - a)

/-- `T_a T_b = e^{i c (a × b)} T_{a + b}`: the group law `hmul` with the phase `c (a × b)`. -/
theorem magTrans_mul (c : ℝ) (a b : ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) :
    magTrans c a (magTrans c b ψ) r
      = Complex.exp (Complex.I * c * (a.1 * b.2 - a.2 * b.1)) * magTrans c (a + b) ψ r := by
  simp only [magTrans, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  rw [show r - a - b = r - (a + b) by abel]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The two orders differ by the phase `e^{2ic (a × b)} = e^{iqB (a × b)/ħ}`. -/
theorem magTrans_comm (c : ℝ) (a b : ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) :
    magTrans c a (magTrans c b ψ) r
      = Complex.exp (Complex.I * (2 * c) * (a.1 * b.2 - a.2 * b.1))
          * magTrans c b (magTrans c a ψ) r := by
  simp only [magTrans, Prod.fst_sub, Prod.snd_sub]
  rw [show r - a - b = r - b - a by abel]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ## Lie dragging: brackets of vector fields -/

/-- For linear vector fields `x ↦ A x` and `x ↦ B x`, Mathlib's Lie bracket
`[V, W](x) = DW(x)(V x) - DV(x)(W x)` is `B (A x) - A (B x)`. -/
theorem lieBracket_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) :
    VectorField.lieBracket ℝ (⇑A) (⇑B) x = B (A x) - A (B x) := by
  simp [VectorField.lieBracket, ContinuousLinearMap.fderiv]

/-- The rotation field about the axis `a`, `x ↦ a × x`: a Killing field of the sphere. -/
def rotField (a : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := a ⨯₃ x

/-- Its derivative `u ↦ a × u` is skew-symmetric: the flow of `rotField a` preserves inner
products (Killing's equation). -/
theorem rotField_skew (a u w : Fin 3 → ℝ) : (a ⨯₃ u) ⬝ᵥ w + u ⬝ᵥ (a ⨯₃ w) = 0 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The brackets of the rotation fields close into the cross product, with a minus sign in
Mathlib's convention: `[V_a, V_b] = -V_{a × b}`. -/
theorem killing_bracket (a b x : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ (rotField a) (rotField b) x = -((a ⨯₃ b) ⨯₃ x) := by
  have h : ∀ c : Fin 3 → ℝ, rotField c = ⇑(LinearMap.toContinuousLinearMap (crossProduct c)) := by
    intro c
    rfl
  rw [h a, h b, lieBracket_linear]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [leibniz_cross a b x]
  abel

/-! ## The Riemann tensor of constant curvature -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The curvature tensor of constant sectional curvature `K`:
`R(X, Y)Z = K (⟪Y, Z⟫ X - ⟪X, Z⟫ Y)`. -/
def curvModel (K : ℝ) (X Y Z : E) : E := K • (⟪Y, Z⟫_ℝ • X - ⟪X, Z⟫_ℝ • Y)

/-- Isometries preserve it: `f (R(X, Y)Z) = R(f X, f Y) f Z`. -/
theorem curvModel_isometry (K : ℝ) (f : E →ₗᵢ[ℝ] E) (X Y Z : E) :
    f (curvModel K X Y Z) = curvModel K (f X) (f Y) (f Z) := by
  simp [curvModel, LinearIsometry.inner_map_map]

/-- The first Bianchi identity: `R(X, Y)Z + R(Y, Z)X + R(Z, X)Y = 0`. -/
theorem curvModel_bianchi (K : ℝ) (X Y Z : E) :
    curvModel K X Y Z + curvModel K Y Z X + curvModel K Z X Y = 0 := by
  simp only [curvModel, ← smul_add]
  rw [real_inner_comm X Y, real_inner_comm Y Z, real_inner_comm X Z]
  simp

/-- Antisymmetry in the first two slots. -/
theorem curvModel_antisymm (K : ℝ) (X Y Z : E) :
    curvModel K X Y Z = -curvModel K Y X Z := by
  simp only [curvModel, ← smul_neg, neg_sub]

/-- Its sectional curvature is `K`: `⟪R(X, Y)Y, X⟫ = K (‖X‖² ‖Y‖² - ⟪X, Y⟫²)`. -/
theorem curvModel_sectional (K : ℝ) (X Y : E) :
    ⟪curvModel K X Y Y, X⟫_ℝ = K * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2) := by
  simp only [curvModel, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm X Y]
  ring

/-- The point reflection `-1` keeps the curvature: `R(-X, -Y)(-Z) = -R(X, Y)Z`, three inputs
and one output, an even number of sign changes. -/
theorem curvModel_pointRefl (K : ℝ) (X Y Z : E) :
    curvModel K (-X) (-Y) (-Z) = -curvModel K X Y Z := by
  simp [curvModel, smul_sub, smul_neg]
  abel

/-! ## Why `∇R = 0` in a symmetric space -/

/-- The algebraic core of Cartan's `∇R = 0`: a tensor with four inputs and one output (like `∇R`)
that is invariant under the point reflection `-1`, i.e. `-(T x y z w) = T (-x) (-y) (-z) (-w)`,
is zero, because the five sign changes do not cancel. -/
theorem odd_tensor_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (h : ∀ x y z w, -(T x y z w) = T (-x) (-y) (-z) (-w)) : T = 0 := by
  ext x y z w
  have h1 := h x y z w
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at h1
  have h2 : (2 : ℝ) • T x y z w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  simpa using (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Transport
