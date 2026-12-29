import Mathlib

/-!
# Quantum-first geometry: mirrors, the ε-ball, colour and the Planck length (lesson `quantum_first_mirrors_fields_gravity`)

Geometry can be founded on mirrors instead of points (Hjelmslev, Bachmann; Lučić's book follows this
road). A mirror is an involution, `S² = 1`, which is also the simplest quantum observable.

* Two different mirrors commute exactly when they are perpendicular. `k` pairwise perpendicular
  mirrors fix a subspace of dimension `n - k`, and all `n` together are the point mirror `x ↦ -x`:
  the point is the last step of the ladder, not the first.
* Curvature sits on the hinges, the subspaces of codimension two. Five regular tetrahedra around a
  common edge leave a gap `2π - 5 arccos (1/3) > 0`; six overlap.
* In the normal coordinates of a small ball the metric is `⟪v, w⟫ - ⅓ ⟪R(v, x) x, w⟫` up to second
  order, and the point mirror keeps it whatever the curvature `R` is. The next term, with `∇R`,
  changes its sign.
* In the vacuum around a mass the six sectional curvatures at one point are `2κ, 2κ, -κ, -κ, -κ, -κ`:
  the Ricci tensor vanishes, yet one plane is curved like a sphere and another like a saddle.
* The mirrors of the roots of `SU(3)` exchange the three colours; they generate `S₃`, and the six
  roots are one orbit.
* On a space of two points Connes's Dirac operator has the sign `F`, `F² = 1`, and its commutator
  with a function measures the distance.
* The Compton wavelength of a mass equals its gravitational radius exactly at the Planck mass, and a
  ball smaller than the Planck length lies inside the horizon of the energy needed to see it.
-/

open Real

namespace QuantumFirst

/-! ## Mirrors before points: perpendicular means commuting -/

section Mirrors

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mirror in the hyperplane `u^⊥`, for a unit vector `u`: `R_u(x) = x - 2⟪u, x⟫ u`. -/
noncomputable def mirror (u x : E) : E := x - (2 * ⟪u, x⟫) • u

/-- A mirror is an involution, `R_u² = 1` ... -/
theorem mirror_sq (u x : E) (hu : ‖u‖ = 1) : mirror u (mirror u x) = x := by
  have h : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [mirror, inner_sub_right, real_inner_smul_right, h]
  module

/-- ... and an isometry. -/
theorem inner_mirror (u x y : E) (hu : ‖u‖ = 1) : ⟪mirror u x, mirror u y⟫ = ⟪x, y⟫ := by
  have h : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [mirror, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h,
    real_inner_comm u x]
  ring

/-- It is Mathlib's reflection in the hyperplane `u^⊥`. -/
theorem mirror_eq_reflection (u x : E) (hu : ‖u‖ = 1) : mirror u x = (ℝ ∙ u)ᗮ.reflection x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu, mirror]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, neg_sub, two_smul, two_mul, add_smul]

/-- A mirror fixes exactly its own hyperplane. -/
theorem mirror_eq_self_iff (u x : E) (hu : u ≠ 0) : mirror u x = x ↔ ⟪u, x⟫ = 0 := by
  simp [mirror, sub_eq_self, smul_eq_zero, hu]

/-- How far two mirrors are from commuting. -/
theorem mirror_comm_sub (u v x : E) :
    mirror u (mirror v x) - mirror v (mirror u x)
      = (4 * ⟪u, v⟫) • (⟪v, x⟫ • u - ⟪u, x⟫ • v) := by
  simp only [mirror, inner_sub_right,
    real_inner_smul_right, real_inner_comm u v]
  module

/-- Perpendicular mirrors commute ... -/
theorem mirror_comm (u v x : E) (h : ⟪u, v⟫ = 0) :
    mirror u (mirror v x) = mirror v (mirror u x) := by
  have h2 := mirror_comm_sub u v x
  rwa [h, mul_zero, zero_smul, sub_eq_zero] at h2

/-- ... and two different mirrors commute only if they are perpendicular: perpendicularity is a
property of the group of mirrors (Hjelmslev, Bachmann). -/
theorem mirror_comm_iff (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h1 : u ≠ v)
    (h2 : u ≠ -v) :
    (∀ x, mirror u (mirror v x) = mirror v (mirror u x)) ↔ ⟪u, v⟫ = 0 := by
  refine ⟨fun h => ?_, fun h x => mirror_comm u v x h⟩
  by_contra hne
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h3 := mirror_comm_sub u v u
  rw [h u, sub_self, huu, one_smul] at h3
  have h4 : ⟪v, u⟫ • u = v := by
    rcases smul_eq_zero.mp h3.symm with h5 | h5
    · exact absurd (by linarith) hne
    · exact sub_eq_zero.mp h5
  have h6 : |⟪v, u⟫| = 1 := by
    have h7 := congrArg norm h4
    rwa [norm_smul, hu, hv, mul_one, Real.norm_eq_abs] at h7
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h6 with h7 | h7
  · rw [h7, one_smul] at h4
    exact h1 h4
  · rw [h7, neg_one_smul] at h4
    exact h2 (by rw [← h4, neg_neg])

/-- Two perpendicular mirrors fix their common hinge `u^⊥ ∩ v^⊥` ... -/
theorem mirror_mirror_hinge (u v x : E) (hu : ⟪u, x⟫ = 0) (hv : ⟪v, x⟫ = 0) :
    mirror u (mirror v x) = x := by
  simp [mirror, hu, hv]

/-- ... and reverse the plane of their normals: together they are the half-turn about the hinge. -/
theorem mirror_mirror_normal (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = 0) (a b : ℝ) :
    mirror u (mirror v (a • u + b • v)) = -(a • u + b • v) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, h]
  simp only [mirror, inner_sub_right, inner_add_right, real_inner_smul_right, huu, hvv, h, hvu]
  module

/-- The codimension ladder: `k` pairwise perpendicular mirrors have a common fixed subspace of
dimension `n - k`. For `k = n` only a point is left. -/
theorem ladder_finrank [FiniteDimensional ℝ E] {k : ℕ} (v : Fin k → E)
    (hv : Orthonormal ℝ v) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v))ᗮ
      = Module.finrank ℝ E - k := by
  have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range v))
  rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin] at h
  omega

/-- That subspace is the set of the points fixed by all `k` mirrors. -/
theorem mem_ladder_iff {k : ℕ} (v : Fin k → E) (hv : Orthonormal ℝ v) (x : E) :
    x ∈ (Submodule.span ℝ (Set.range v))ᗮ ↔ ∀ i, mirror (v i) x = x := by
  have hne : ∀ i, v i ≠ 0 := fun i => hv.ne_zero i
  simp only [mirror_eq_self_iff _ _ (hne _)]
  constructor
  · intro h i
    exact (Submodule.mem_orthogonal _ _).mp h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]

end Mirrors

/-! ## In coordinates: `n` mirrors make a point -/

section Coordinates

open scoped symmDiff

variable {n : ℕ}

/-- The product of the coordinate mirrors `x_i ↦ -x_i`, `i ∈ s`. They commute, so the product
depends only on the set `s`. -/
def coordMirrors (s : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if j ∈ s then -x j else x j

/-- One coordinate mirror is the mirror `x - 2 (e_i · x) e_i` in the hyperplane `x_i = 0`. -/
theorem coordMirrors_singleton (i : Fin n) (x : Fin n → ℝ) :
    coordMirrors {i} x = x - (2 * (Pi.single i 1 ⬝ᵥ x)) • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h
    simp [coordMirrors]
    ring
  · simp [coordMirrors, h]

/-- Two products of coordinate mirrors compose to the product over the symmetric difference: a
mirror used twice cancels. -/
theorem coordMirrors_comp (s t : Finset (Fin n)) (x : Fin n → ℝ) :
    coordMirrors s (coordMirrors t x) = coordMirrors (s ∆ t) x := by
  ext j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [coordMirrors, Finset.mem_symmDiff, hs, ht]

theorem coordMirrors_comm (s t : Finset (Fin n)) (x : Fin n → ℝ) :
    coordMirrors s (coordMirrors t x) = coordMirrors t (coordMirrors s x) := by
  rw [coordMirrors_comp, coordMirrors_comp, symmDiff_comm]

/-- `k` mirrors fix exactly the subspace where their `k` coordinates vanish: codimension `k`. -/
theorem coordMirrors_eq_self_iff (s : Finset (Fin n)) (x : Fin n → ℝ) :
    coordMirrors s x = x ↔ ∀ j ∈ s, x j = 0 := by
  constructor
  · intro h j hj
    have h2 := congrFun h j
    simp only [coordMirrors, hj, ite_true] at h2
    linarith
  · intro h
    ext j
    by_cases hj : j ∈ s
    · simp [coordMirrors, hj, h j hj]
    · simp [coordMirrors, hj]

/-- All `n` mirrors together are the point mirror `x ↦ -x`: the point is the intersection of `n`
commuting mirrors. -/
theorem coordMirrors_univ (x : Fin n → ℝ) :
    coordMirrors Finset.univ x = -x := by
  ext j
  simp [coordMirrors]

/-- In space: three mirrors, one after the other. -/
theorem three_mirrors_point (x : Fin 3 → ℝ) :
    coordMirrors {0} (coordMirrors {1} (coordMirrors {2} x)) = -x := by
  ext j
  fin_cases j <;> simp [coordMirrors]

/-- In spacetime: four mirrors. -/
theorem four_mirrors_point (x : Fin 4 → ℝ) :
    coordMirrors {0} (coordMirrors {1} (coordMirrors {2} (coordMirrors {3} x))) = -x := by
  ext j
  fin_cases j <;> simp [coordMirrors]

end Coordinates

/-! ## Curvature sits on the hinges: five tetrahedra around an edge -/

section Hinge

/-- The regular tetrahedron with the vertices `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`,
`(-1, -1, 1)`: the face opposite to a vertex `v` has the inward normal `v`. Two such normals have
the cosine `-1/3`, so the dihedral angle between two faces is `π - arccos (-1/3) = arccos (1/3)`. -/
theorem tetrahedron_normals :
    (![1, 1, 1] ⬝ᵥ ![1, -1, -1] : ℝ)
      / (√(![1, 1, 1] ⬝ᵥ ![1, 1, 1] : ℝ) * √(![1, -1, -1] ⬝ᵥ ![1, -1, -1] : ℝ)) = -1 / 3 := by
  have h : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  norm_num [dotProduct, Fin.sum_univ_three, h]

theorem dihedral_eq : π - arccos (-1 / 3 : ℝ) = arccos (1 / 3) := by
  rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring, arccos_neg]
  ring

/-- `cos 72° = (√5 - 1)/4`. -/
theorem cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  nlinarith [h]

/-- Five regular tetrahedra around a common edge leave a gap: the deficit angle of the hinge is
positive, as in the 600-cell that tiles the 3-sphere ... -/
theorem five_tetrahedra_deficit : 0 < 2 * π - 5 * arccos (1 / 3 : ℝ) := by
  have h5 : √5 < 7 / 3 := by
    rw [show (7 / 3 : ℝ) = √((7 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos : cos (2 * π / 5) < 1 / 3 := by
    rw [cos_two_pi_div_five]
    linarith
  have h1 : arccos (1 / 3 : ℝ) < arccos (cos (2 * π / 5)) :=
    arccos_lt_arccos (by linarith [neg_one_le_cos (2 * π / 5)]) hcos (by norm_num)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at h1
  linarith

/-- ... while six would overlap: regular tetrahedra do not tile flat space. -/
theorem six_tetrahedra_excess : 2 * π - 6 * arccos (1 / 3 : ℝ) < 0 := by
  have h1 : arccos (cos (π / 3)) < arccos (1 / 3 : ℝ) := by
    rw [cos_pi_div_three]
    exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at h1
  linarith

end Hinge

/-! ## The ε-ball: the point mirror keeps the metric to second order -/

section NormalCoordinates

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric in normal coordinates up to second order,
`g₂(x)(v, w) = ⟪v, w⟫ - ⅓ ⟪R(v, x) x, w⟫`, for a trilinear curvature `R`. -/
noncomputable def g2 (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x v w : E) : ℝ :=
  ⟪v, w⟫ - 1 / 3 * ⟪R v x x, w⟫

/-- The third-order term, `g₃(x)(v, w) = -⅙ ⟪(∇R)(x; v, x) x, w⟫`, for a four-linear `∇R`. -/
noncomputable def g3 (D : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x v w : E) : ℝ :=
  -(1 / 6) * ⟪D x v x x, w⟫

/-- The point mirror `x ↦ -x` carries the metric at `-x`, applied to `-v`, `-w`, back to `x`.
The second-order metric does not notice: whatever the curvature, the mirror is an isometry
up to second order. -/
theorem g2_mirror (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x v w : E) :
    g2 R (-x) (-v) (-w) = g2 R x v w := by
  simp [g2]

/-- The third-order term changes its sign. -/
theorem g3_mirror (D : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x v w : E) :
    g3 D (-x) (-v) (-w) = -g3 D x v w := by
  simp [g3]

/-- So the mirror keeps the metric to third order exactly when the gradient term vanishes: the
algebraic shadow of Cartan's theorem that the mirrors are isometries if and only if `∇R = 0`. -/
theorem mirror_isometry_iff (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (D : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) :
    (∀ x v w, g2 R (-x) (-v) (-w) + g3 D (-x) (-v) (-w) = g2 R x v w + g3 D x v w)
      ↔ ∀ x v w, g3 D x v w = 0 := by
  constructor
  · intro h x v w
    have h2 := h x v w
    rw [g2_mirror, g3_mirror] at h2
    linarith
  · intro h x v w
    rw [g2_mirror, g3_mirror, h]
    simp

end NormalCoordinates

/-! ## One point, two signs: the tidal curvature of the vacuum -/

section Tidal

/-- The coordinate of the plane spanned by `x`, `y` on the coordinate plane `(i, j)`. -/
def plane (i j : Fin 4) (x y : Fin 4 → ℝ) : ℝ := x i * y j - x j * y i

/-- The curvature tensor `Rm(x, y, z, w) = ⟪R(x, y) z, w⟫` of the Schwarzschild vacuum at one
point, in the frame (time, radial, two transverse directions) and in units of
`κ = GM / (c² r³)`: the sectional curvature is `2κ` on the planes `(0, 1)` and `(2, 3)` and `-κ`
on the other four coordinate planes. -/
def tidal (κ : ℝ) (x y z w : Fin 4 → ℝ) : ℝ :=
  2 * κ * (plane 0 1 x y * plane 0 1 w z + plane 2 3 x y * plane 2 3 w z)
    - κ * (plane 0 2 x y * plane 0 2 w z + plane 0 3 x y * plane 0 3 w z
      + plane 1 2 x y * plane 1 2 w z + plane 1 3 x y * plane 1 3 w z)

/-- The unit vector of the axis `i`. -/
def e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

theorem tidal_antisymm (κ : ℝ) (x y z w : Fin 4 → ℝ) : tidal κ y x z w = -tidal κ x y z w := by
  simp only [tidal, plane]
  ring

theorem tidal_pair_symm (κ : ℝ) (x y z w : Fin 4 → ℝ) : tidal κ z w x y = tidal κ x y z w := by
  simp only [tidal, plane]
  ring

/-- The first Bianchi identity: `tidal κ` is an algebraic curvature tensor. -/
theorem tidal_bianchi (κ : ℝ) (x y z w : Fin 4 → ℝ) :
    tidal κ x y z w + tidal κ y z x w + tidal κ z x y w = 0 := by
  simp only [tidal, plane]
  ring

/-- The sectional curvatures of the six coordinate planes. -/
theorem tidal_sectional (κ : ℝ) :
    tidal κ (e 0) (e 1) (e 1) (e 0) = 2 * κ ∧ tidal κ (e 2) (e 3) (e 3) (e 2) = 2 * κ ∧
    tidal κ (e 0) (e 2) (e 2) (e 0) = -κ ∧ tidal κ (e 0) (e 3) (e 3) (e 0) = -κ ∧
    tidal κ (e 1) (e 2) (e 2) (e 1) = -κ ∧ tidal κ (e 1) (e 3) (e 3) (e 1) = -κ := by
  simp [tidal, plane, e]

/-- The vacuum: the Ricci tensor `Ric(u, w) = Σᵢ Rm(u, eᵢ, eᵢ, w)` vanishes. -/
theorem tidal_ricci (κ : ℝ) (u w : Fin 4 → ℝ) :
    ∑ i, tidal κ u (e i) (e i) w = 0 := by
  simp [Fin.sum_univ_four, tidal, plane, e]
  ring

/-- Yet at the same point one plane is curved like a sphere and another like a saddle. -/
theorem tidal_two_signs (κ : ℝ) (hκ : 0 < κ) :
    0 < tidal κ (e 2) (e 3) (e 3) (e 2) ∧ tidal κ (e 1) (e 2) (e 2) (e 1) < 0 := by
  obtain ⟨-, h1, -, -, h2, -⟩ := tidal_sectional κ
  rw [h1, h2]
  constructor <;> linarith

/-- Normalizing: in the unit of length `ℓ = 1 / √|K|` a curvature `K ≠ 0` becomes `+1` or `-1`. -/
theorem normalize_curvature (K : ℝ) (hK : K ≠ 0) :
    K * (1 / √|K|) ^ 2 = 1 ∨ K * (1 / √|K|) ^ 2 = -1 := by
  have h : 0 < |K| := abs_pos.mpr hK
  rw [one_div, inv_pow, Real.sq_sqrt h.le]
  rcases lt_or_gt_of_ne hK with hneg | hpos
  · right
    rw [abs_of_neg hneg]
    field_simp
  · left
    rw [abs_of_pos hpos]
    field_simp

end Tidal

/-! ## Mirrors in charge space: the Weyl group of colour -/

section Weyl

/-- The mirror of a root `α`: `s_α(x) = x - 2 (α · x) / (α · α) α`. -/
noncomputable def rootMirror (α x : Fin 3 → ℝ) : Fin 3 → ℝ := x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α

/-- The roots of `SU(3)` are the six vectors `eᵢ - eⱼ`, `i ≠ j`, in the plane
`x₀ + x₁ + x₂ = 0`. -/
def root (i j : Fin 3) : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1

theorem root_sum (i j : Fin 3) : ∑ k, root i j k = 0 := by
  fin_cases i <;> fin_cases j <;> simp [root]

theorem root_dot_self (i j : Fin 3) (h : i ≠ j) : root i j ⬝ᵥ root i j = 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [root, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The two simple roots make the angle `120°`, `cos = -1/2`, so their mirrors meet at `60°`. -/
theorem simple_roots_angle :
    root 0 1 ⬝ᵥ root 1 2 / (√(root 0 1 ⬝ᵥ root 0 1) * √(root 1 2 ⬝ᵥ root 1 2)) = cos (2 * π / 3) := by
  have h : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  rw [root_dot_self 0 1 (by decide), root_dot_self 1 2 (by decide), h, Real.mul_self_sqrt (by norm_num)]
  simp [root, dotProduct, Fin.sum_univ_three]
  norm_num

/-- A root mirror swaps two coordinates: the mirror of `eᵢ - eⱼ` exchanges the colours `i`, `j`. -/
theorem rootMirror_root (i j : Fin 3) (h : i ≠ j) (x : Fin 3 → ℝ) :
    rootMirror (root i j) x = x ∘ Equiv.swap i j := by
  rw [rootMirror, root_dot_self i j h]
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [root, dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def]

/-- The mirror of the first simple root. -/
noncomputable def s₁ (x : Fin 3 → ℝ) : Fin 3 → ℝ := rootMirror (root 0 1) x

/-- The mirror of the second simple root. -/
noncomputable def s₂ (x : Fin 3 → ℝ) : Fin 3 → ℝ := rootMirror (root 1 2) x

theorem s₁_apply (x : Fin 3 → ℝ) : s₁ x = ![x 1, x 0, x 2] := by
  rw [s₁, rootMirror_root 0 1 (by decide)]
  ext k
  fin_cases k <;> simp [Equiv.swap_apply_def]

theorem s₂_apply (x : Fin 3 → ℝ) : s₂ x = ![x 0, x 2, x 1] := by
  rw [s₂, rootMirror_root 1 2 (by decide)]
  ext k
  fin_cases k <;> simp [Equiv.swap_apply_def]

/-- The braid relation of two mirrors at `60°`: `s₁ s₂ s₁ = s₂ s₁ s₂`. -/
theorem braid (x : Fin 3 → ℝ) : s₁ (s₂ (s₁ x)) = s₂ (s₁ (s₂ x)) := by
  simp [s₁_apply, s₂_apply]

/-- Their product is a rotation by `120°`: three of them give the identity. -/
theorem rotation_order_three (x : Fin 3 → ℝ) : s₁ (s₂ (s₁ (s₂ (s₁ (s₂ x))))) = x := by
  simp only [s₁_apply, s₂_apply]
  ext k
  fin_cases k <;> simp

/-- The mirrors do not commute. -/
theorem weyl_noncomm : s₁ (s₂ ![1, 0, -1]) ≠ s₂ (s₁ ![1, 0, -1]) := by
  simp only [s₁_apply, s₂_apply]
  intro h
  have := congrFun h 0
  simp at this

/-- The group generated by the two simple mirrors is the whole symmetric group `S₃` ... -/
theorem weyl_generated :
    Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  have h := Equiv.Perm.mclosure_swap_castSucc_succ 2
  have hr : (Set.range fun i : Fin 2 => Equiv.swap (Fin.castSucc i) (Fin.succ i))
      = ({Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) := by
    ext σ
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hr] at h
  rw [eq_top_iff]
  intro σ _
  have hσ : σ ∈ Submonoid.closure ({Equiv.swap 0 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) := by
    rw [h]
    trivial
  exact Subgroup.le_closure_toSubmonoid _ hσ

/-- ... which has six elements. -/
theorem weyl_card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- A permutation of the colours carries the root `eᵢ - eⱼ` to the root of the permuted colours. -/
theorem root_comp_symm (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    root i j ∘ σ.symm = root (σ i) (σ j) := by
  ext m
  simp [root, Pi.single_apply, Equiv.symm_apply_eq]

/-- The Weyl group carries any root to any other root: the six coloured gluons are one orbit. -/
theorem roots_transitive (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 3), root i j ∘ σ.symm = root k l := by
  have h : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → ∃ σ : Equiv.Perm (Fin 3), σ i = k ∧ σ j = l := by
    decide
  obtain ⟨σ, h1, h2⟩ := h i j k l hij hkl
  exact ⟨σ, by rw [root_comp_symm, h1, h2]⟩

end Weyl

/-! ## Connes's distance between two points -/

section Connes

/-- The Dirac operator of a space of two points at the distance `d`: `D = (1/d) σ_x`. -/
noncomputable def dirac2 (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / d; 1 / d, 0]

/-- A function on the two points, as a diagonal matrix. -/
def fn2 (a₁ a₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a₁, 0; 0, a₂]

/-- The sign `F = D / |D|` of the Dirac operator is a mirror: `F² = 1`. -/
theorem dirac2_sign_sq (d : ℝ) (hd : 0 < d) : (d • dirac2 d) * (d • dirac2 d) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dirac2, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The commutator `[D, a]` stretches every vector by the factor `|a₁ - a₂| / d`: its norm is at
most `1` exactly when `|a₁ - a₂| ≤ d`, so the largest difference of such a function is `d`. -/
theorem connes_two_points (d a₁ a₂ : ℝ) (x : Fin 2 → ℝ) :
    ((dirac2 d * fn2 a₁ a₂ - fn2 a₁ a₂ * dirac2 d).mulVec x)
        ⬝ᵥ ((dirac2 d * fn2 a₁ a₂ - fn2 a₁ a₂ * dirac2 d).mulVec x)
      = ((a₁ - a₂) / d) ^ 2 * (x ⬝ᵥ x) := by
  simp [dirac2, fn2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

end Connes

/-! ## The Planck length: where the ε-ball becomes its own horizon -/

section Planck

variable (ħ G c : ℝ)

/-- The Planck length `ℓ_P = √(ħG/c³)`. -/
noncomputable def planckLength : ℝ := √(ħ * G / c ^ 3)

/-- The Planck mass `m_P = √(ħc/G)`. -/
noncomputable def planckMass : ℝ := √(ħ * c / G)

/-- The reduced Compton wavelength `ħ/(mc)` equals the gravitational radius `Gm/c²` exactly for
the Planck mass ... -/
theorem compton_eq_grav_iff (hħ : 0 < ħ) (hG : 0 < G) (hc : 0 < c) {m : ℝ} (hm : 0 < m) :
    ħ / (m * c) = G * m / c ^ 2 ↔ m = planckMass ħ G c := by
  have key : ħ / (m * c) = G * m / c ^ 2 ↔ m ^ 2 = ħ * c / G := by
    rw [div_eq_div_iff (by positivity) (by positivity), eq_div_iff hG.ne']
    constructor <;> intro h <;> nlinarith [mul_pos hc hc, mul_pos hm hc]
  rw [key, planckMass]
  constructor
  · intro h
    rw [← h, Real.sqrt_sq hm.le]
  · intro h
    rw [h, Real.sq_sqrt (by positivity)]

/-- ... and their common value is the Planck length. -/
theorem compton_planck (hħ : 0 < ħ) (hG : 0 < G) (hc : 0 < c) :
    ħ / (planckMass ħ G c * c) = planckLength ħ G c := by
  have hm : 0 < planckMass ħ G c := Real.sqrt_pos.mpr (by positivity)
  have hm2 : planckMass ħ G c * planckMass ħ G c = ħ * c / G := Real.mul_self_sqrt (by positivity)
  symm
  rw [planckLength, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  field_simp at hm2
  nlinarith [hm2]

/-- To see a region of the size `ε` one needs the momentum `ħ/ε`, a mass `ħ/(εc)`. Its
gravitational radius is `ℓ_P² / ε` ... -/
theorem probe_radius (hG : 0 < G) (hħ : 0 < ħ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    G * (ħ / (ε * c)) / c ^ 2 = planckLength ħ G c ^ 2 / ε := by
  rw [planckLength, Real.sq_sqrt (by positivity)]
  field_simp

/-- ... which is larger than `ε` itself as soon as `ε < ℓ_P`: the ε-ball is inside its own
horizon. -/
theorem self_horizon (hG : 0 < G) (hħ : 0 < ħ) (hc : 0 < c) {ε : ℝ}
    (hε : 0 < ε) (h : ε < planckLength ħ G c) : ε < G * (ħ / (ε * c)) / c ^ 2 := by
  rw [probe_radius ħ G c hG hħ hc hε, lt_div_iff₀ hε]
  nlinarith

end Planck

end QuantumFirst
