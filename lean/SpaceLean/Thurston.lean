import Mathlib
import SpaceLean.Transport

/-!
# Thurston's eight geometries: the algebra of lesson `thurston_geometries`

* the rotation generators and their brackets (`so3_bracket`);
* the frame method: in Milnor's frame the connection of a left-invariant metric is
  `∇_{e_i} = μ_i L_i`, so the curvature operator of a coordinate plane is a multiple of the third
  generator (`frame_curvature`); the sectional curvatures `secK`, Milnor's formula for the Ricci
  curvature (`milnor_ricci`) and the values for Nil, Sol, `SL₂`, `SU(2)` and the motions of the plane;
* Nil: the group law and its matrix form, the commutator, the invariant form `dz - x dy`, the
  dilation, the link with the magnetic translations of `Transport.lean`, the lift of a circle and
  the helix that is shorter than the vertical segment;
* Sol: the group law, the invariance of the metric, the cat map and its eigenvalue;
* the right-angled dodecahedron of hyperbolic space.
-/

namespace Thurston

noncomputable section

/-! ## The rotation generators -/

/-- The infinitesimal rotation about the first axis: `Lx v = e₁ × v`. -/
def Lx : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The infinitesimal rotation about the second axis. -/
def Ly : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- The infinitesimal rotation about the third axis. -/
def Lz : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The brackets of the Lie algebra of the rotations. -/
theorem so3_bracket :
    Lx * Ly - Ly * Lx = Lz ∧ Ly * Lz - Lz * Ly = Lx ∧ Lz * Lx - Lx * Lz = Ly := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_three]

/-! ## The frame method -/

/-- In Milnor's frame, `[e₂, e₃] = λ₁ e₁`, `[e₃, e₁] = λ₂ e₂`, `[e₁, e₂] = λ₃ e₃`, Koszul's formula
gives `∇_{e_i} = μ_i L_i`. The curvature operator of the plane `(e₁, e₂)`,
`[∇_{e₁}, ∇_{e₂}] - ∇_{[e₁, e₂]}`, is then a multiple of the third generator. -/
theorem frame_curvature (l3 m1 m2 m3 : ℝ) :
    (m1 • Lx) * (m2 • Ly) - (m2 • Ly) * (m1 • Lx) - l3 • (m3 • Lz)
      = (m1 * m2 - l3 * m3) • Lz := by
  have h : Lx * Ly - Ly * Lx = Lz := so3_bracket.1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  linear_combination (norm := module) (m1 * m2) • h

/-- The sectional curvatures of the planes `(e₁, e₂)`, `(e₁, e₃)`, `(e₂, e₃)` in Milnor's frame:
`K(e_i, e_j) = λ_k μ_k - μ_i μ_j` with `μ_i = (λ₁ + λ₂ + λ₃)/2 - λ_i`. -/
def secK (l1 l2 l3 : ℝ) : ℝ × ℝ × ℝ :=
  (l3 * ((l1 + l2 - l3) / 2) - (l2 + l3 - l1) / 2 * ((l1 + l3 - l2) / 2),
   l2 * ((l1 + l3 - l2) / 2) - (l2 + l3 - l1) / 2 * ((l1 + l2 - l3) / 2),
   l1 * ((l2 + l3 - l1) / 2) - (l1 + l3 - l2) / 2 * ((l1 + l2 - l3) / 2))

/-- Milnor's formula: the Ricci curvature of `e₁`, the sum of two sectional curvatures, is `2 μ₂ μ₃`. -/
theorem milnor_ricci (l1 l2 l3 : ℝ) :
    (secK l1 l2 l3).1 + (secK l1 l2 l3).2.1
      = 2 * ((l1 + l3 - l2) / 2) * ((l1 + l2 - l3) / 2) := by
  simp only [secK]
  ring

/-- Nil, `[e₁, e₂] = e₃`: one negative and two positive curvatures. -/
theorem nil_curvature : secK 0 0 1 = (-3 / 4, 1 / 4, 1 / 4) := by
  norm_num [secK]

/-- Sol in Milnor's frame, `[e₂, e₃] = e₁`, `[e₃, e₁] = -e₂`. -/
theorem sol_curvature : secK 1 (-1) 0 = (1, -1, -1) := by
  norm_num [secK]

/-- The geometry of `SL₂` over the hyperbolic plane of curvature `-1`. -/
theorem sl2_curvature : secK 1 1 (-1) = (-7 / 4, 1 / 4, 1 / 4) := by
  norm_num [secK]

/-- The unit three-sphere as the group `SU(2)`. -/
theorem su2_curvature : secK 2 2 2 = (1, 1, 1) := by
  norm_num [secK]

/-- The group of motions of the plane carries a flat metric: it adds no geometry. -/
theorem plane_motions_flat : secK 1 1 0 = (0, 0, 0) := by
  norm_num [secK]

/-! ## Nil -/

/-- The product of the Heisenberg group in the coordinates of its matrices. -/
def heis (g h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.1 * h.2.1)

/-- The same product, as a product of upper triangular matrices. -/
theorem heis_matrix (x y z x' y' z' : ℝ) :
    (!![1, x, z; 0, 1, y; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * !![1, x', z'; 0, 1, y'; 0, 0, 1]
      = !![1, x + x', z + z' + x * y'; 0, 1, y + y'; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem heis_assoc (g h k : ℝ × ℝ × ℝ) : heis (heis g h) k = heis g (heis h k) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [heis] <;> ring

/-- Two horizontal translations commute up to a vertical one, by the area of their rectangle. -/
theorem heis_commutator (a b : ℝ) :
    heis (heis (heis (a, 0, 0) (0, b, 0)) (-a, 0, 0)) (0, -b, 0)
      = (0, 0, a * b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [heis] <;> ring

/-- A left translation keeps the form `dz - x dy`: the translation by `(a, b, c)` moves the first
coordinate `x` to `a + x` and the velocity `(p, q, r)` to `(p, q, r + a q)`. -/
theorem heis_form_invariant (a x q r : ℝ) : (r + a * q) - (a + x) * q = r - x * q := by
  ring

/-- The dilation `(x, y, z) ↦ (t x, t y, t² z)`. -/
def dil (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (t * p.1, t * p.2.1, t ^ 2 * p.2.2)

/-- The dilation is an automorphism of the group; it multiplies volumes by `t⁴`. -/
theorem heis_dilation (t : ℝ) (g h : ℝ × ℝ × ℝ) : heis (dil t g) (dil t h) = dil t (heis g h) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [heis, dil] <;> ring

/-- The symmetric height `s = z - x y / 2`, with the point of the plane in front. -/
def toMag (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((p.1, p.2.1), p.2.2 - p.1 * p.2.1 / 2)

/-- In the symmetric height the law of Nil is the law of the magnetic translations of lesson `mirrors_transport_lie_riemann` in
the field `B = 1`. -/
theorem heis_magnetic (g h : ℝ × ℝ × ℝ) :
    toMag (heis g h) = Transport.hmul 1 (toMag g) (toMag h) := by
  refine Prod.ext (Prod.ext rfl rfl) ?_
  simp only [toMag, heis, Transport.hmul]
  ring

/-- The horizontal lift of the circle of radius `r`: the height `z = (r²/2)(t + sin t cos t)` over
the point `(r cos t, r sin t)` grows at the rate `x ẏ`. -/
theorem lift_circle (r t : ℝ) :
    HasDerivAt (fun s => r ^ 2 / 2 * (s + Real.sin s * Real.cos s))
      (r * Real.cos t * (r * Real.cos t)) t :=
  (((hasDerivAt_id t).add ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).const_mul
    (r ^ 2 / 2)).congr_deriv (by linear_combination (-(r ^ 2 / 2)) * Real.sin_sq_add_cos_sq t)

/-- One turn of the lift rises by the area of the disc. -/
theorem lift_circle_turn (r : ℝ) :
    r ^ 2 / 2 * (2 * Real.pi + Real.sin (2 * Real.pi) * Real.cos (2 * Real.pi))
      - r ^ 2 / 2 * (0 + Real.sin 0 * Real.cos 0) = Real.pi * r ^ 2 := by
  rw [Real.sin_two_pi, Real.sin_zero]
  ring

/-- The helix over a circle of radius `ρ` has the length `2π√(1 + ρ²)` and climbs `2π + πρ²`: it
is shorter than the vertical segment between its ends. -/
theorem helix_shorter (ρ : ℝ) (hρ : ρ ≠ 0) :
    (2 * Real.pi) ^ 2 * (1 + ρ ^ 2) < (2 * Real.pi + Real.pi * ρ ^ 2) ^ 2 := by
  have h : 0 < Real.pi ^ 2 * ρ ^ 4 := by positivity
  nlinarith [h]

/-! ## Sol -/

/-- The product of Sol. -/
def sol (g h : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g.1 + Real.exp (-g.2.2) * h.1, g.2.1 + Real.exp g.2.2 * h.2.1, g.2.2 + h.2.2)

theorem sol_assoc (g h k : ℝ × ℝ × ℝ) : sol (sol g h) k = sol g (sol h k) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [sol, neg_add, Real.exp_add] <;> ring

/-- The left translation by `(a, b, c)` keeps `e^{2z}dx² + e^{-2z}dy² + dz²`: it moves the height
`z` to `c + z` and the velocity `(p, q, r)` to `(e^{-c} p, e^{c} q, r)`. -/
theorem sol_metric_invariant (c z p q r : ℝ) :
    Real.exp (c + z) ^ 2 * (Real.exp (-c) * p) ^ 2
        + Real.exp (-(c + z)) ^ 2 * (Real.exp c * q) ^ 2 + r ^ 2
      = Real.exp z ^ 2 * p ^ 2 + Real.exp (-z) ^ 2 * q ^ 2 + r ^ 2 := by
  have h1 : Real.exp (c + z) * Real.exp (-c) = Real.exp z := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(c + z)) * Real.exp c = Real.exp (-z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (c + z) ^ 2 * (Real.exp (-c) * p) ^ 2
        + Real.exp (-(c + z)) ^ 2 * (Real.exp c * q) ^ 2 + r ^ 2
      = (Real.exp (c + z) * Real.exp (-c)) ^ 2 * p ^ 2
        + (Real.exp (-(c + z)) * Real.exp c) ^ 2 * q ^ 2 + r ^ 2 := by ring
    _ = Real.exp z ^ 2 * p ^ 2 + Real.exp (-z) ^ 2 * q ^ 2 + r ^ 2 := by rw [h1, h2]

/-- The cat map has determinant one and trace three. -/
theorem cat_map : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
  norm_num [Matrix.det_fin_two_of, Matrix.trace_fin_two_of]

/-- Its expanding eigenvalue is the square of the golden ratio, and the other one is its inverse. -/
theorem cat_eigenvalue :
    ((3 + Real.sqrt 5) / 2) ^ 2 - 3 * ((3 + Real.sqrt 5) / 2) + 1 = 0 ∧
      (3 + Real.sqrt 5) / 2 = ((1 + Real.sqrt 5) / 2) ^ 2 ∧
      (3 + Real.sqrt 5) / 2 * ((3 - Real.sqrt 5) / 2) = 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h]

/-- A matrix of determinant one with a real eigenvalue `x`, a root of `x² - t x + 1`, has a trace
`t` with `t² ≥ 4`: below that the matrix is a rotation. -/
theorem real_eigenvalue_trace (t x : ℝ) (h : x ^ 2 - t * x + 1 = 0) :
    4 ≤ t ^ 2 := by
  nlinarith [sq_nonneg (2 * x - t)]

/-! ## The right-angled dodecahedron -/

/-- A regular dodecahedron of hyperbolic space with the vertices at the distance `R` from its
centre has the dihedral angle `θ` with `cos θ = (t² - 1/√5)/(1 - t²)`, `t² = (5 + 2√5)/15 · tanh² R`,
and the edge `ℓ` with `cosh ℓ = (1 - tanh² R · √5/3)/(1 - tanh² R)`. For `tanh² R = 3(√5 - 2)` the
angle is right and `cosh ℓ` is the golden ratio. -/
theorem right_angled_dodecahedron :
    (5 + 2 * Real.sqrt 5) / 15 * (3 * (Real.sqrt 5 - 2)) = 1 / Real.sqrt 5 ∧
      (1 - 3 * (Real.sqrt 5 - 2) * (Real.sqrt 5 / 3))
          / (1 - 3 * (Real.sqrt 5 - 2))
        = (1 + Real.sqrt 5) / 2 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 5 < 7 / 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor
  · rw [eq_div_iff hpos.ne']
    linear_combination ((2 * Real.sqrt 5 + 1) / 5) * h
  · rw [div_eq_iff (by linarith : (0 : ℝ) < 1 - 3 * (Real.sqrt 5 - 2)).ne']
    linear_combination (1 / 2) * h

end

end Thurston
