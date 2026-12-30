import Mathlib

/-!
# Curvature of a metric

Lessons `dg_surfaces_curvature`, `mirrors_transport_lie_riemann` and `gauss_bonnet`.

A metric on a piece of the plane of the parameters is three functions `E`, `F`, `G` of `(u, v)`
(`SurfaceMetric`). Mathlib has no curvature of a metric yet, so everything is built here from the
derivatives of these three functions, for every metric of the class `C²`.

* **The connection.** The Christoffel symbols are computed from the metric (`nUU`, `nUV`, `nVV`),
  and they are the only ones that keep it (`christoffel`). The covariant derivative has no torsion
  (`torsion_free`) and keeps the metric (`compatible_U`, `compatible_V`).
* **The curvature** `K` is read from the metric by Gauss's equation. Two covariant derivatives do
  not commute, and the defect is `K` for every field (`gauss_commutator`). Only the first and
  second derivatives of `E`, `F`, `G` enter (`gauss_formula`).
* **Surfaces in space.** Gauss's equation with the second fundamental form, in every dimension
  (`gauss_equation`); the *Theorema Egregium* (`egregium`) and its reading by bending
  (`egregium_isometric`).
* **Families of metrics.** `L (du² + dv²)` (`K_liouville`; `K_conformal_log` for `L = λ²`),
  Jacobi's metric `(E - V)(du² + dv²)` (`K_jacobi`), geodesic polar coordinates `dr² + f² dθ²`
  (`K_polar`) and surfaces of revolution (`K_revolution`); the half-plane, Riemann's metric
  `(2 |dz| / (1 + κ |z|²))²` with Poincaré's disc, the catenoid, the sphere and the three models of
  constant curvature (`K_half_plane`, `K_stereographic`, `K_disc`, `K_catenoid`, `K_sphere`,
  `K_models`).
* **Parallel transport.** In an orthonormal frame a parallel vector turns at the rate `-ω(c')`
  (`hasDerivAt_frame`), and `dω = -K dA` (`d_omega`). So the transport around any coordinate
  rectangle is the rotation by the curvature inside (`holonomy_rectangle`).
* **Gauss and Bonnet** for any coordinate rectangle: curvature inside, geodesic curvature of the
  four sides and the exterior angles make `2π` (`gauss_bonnet_rectangle`).

Green's formula enters through Mathlib's divergence theorem on a rectangle, and this is why the
last two theorems are about rectangles: a region with any other smooth boundary needs Stokes'
theorem for it, which Mathlib does not have yet.
-/

open Real Filter Topology
open scoped InnerProductSpace

/-- **A metric on a piece of the plane of the parameters** `(u, v)`: the coefficients of
`E du² + 2 F du dv + G dv²` (lesson `dg_surfaces_curvature`, §1.D). -/
structure SurfaceMetric where
  /-- The coefficient of `du²`, the square of the length of `U`. -/
  E : ℝ × ℝ → ℝ
  /-- The coefficient of `2 du dv`, the scalar product of `U` and `V`. -/
  F : ℝ × ℝ → ℝ
  /-- The coefficient of `dv²`, the square of the length of `V`. -/
  G : ℝ × ℝ → ℝ

namespace SurfaceMetric

/-! ## Partial derivatives -/

section Partial
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The partial derivative `∂f/∂u` of a function on the plane of the parameters. -/
noncomputable def dU (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ f p (1, 0)

/-- The partial derivative `∂f/∂v`. -/
noncomputable def dV (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ f p (0, 1)

/-- The two partial derivatives commute. -/
theorem dU_dV_comm {f : ℝ × ℝ → V} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    dU (dV f) p = dV (dU f) p := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have h3 : ∀ w : ℝ × ℝ,
      fderiv ℝ (fun q => fderiv ℝ f q w) p = (fderiv ℝ (fderiv ℝ f) p).flip w := by
    intro w
    have := (h1.hasFDerivAt).clm_apply (hasFDerivAt_const w p)
    rw [this.fderiv]
    ext <;> simp
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [h3, h3]
  simpa using h2

private theorem contDiffAt_dU {f : ℝ × ℝ → V} {p : ℝ × ℝ} {n m : ℕ∞} (hf : ContDiffAt ℝ n f p)
    (h : m + 1 ≤ n) : ContDiffAt ℝ m (dU f) p :=
  (hf.fderiv_right (m := m) (by exact_mod_cast h)).clm_apply contDiffAt_const

private theorem contDiffAt_dV {f : ℝ × ℝ → V} {p : ℝ × ℝ} {n m : ℕ∞} (hf : ContDiffAt ℝ n f p)
    (h : m + 1 ≤ n) : ContDiffAt ℝ m (dV f) p :=
  (hf.fderiv_right (m := m) (by exact_mod_cast h)).clm_apply contDiffAt_const

private theorem dU_congr {f g : ℝ × ℝ → V} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : dU f p = dU g p := by
  rw [dU, dU, h.fderiv_eq]

private theorem dV_congr {f g : ℝ × ℝ → V} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : dV f p = dV g p := by
  rw [dV, dV, h.fderiv_eq]

end Partial

/-! ## A metric and its connection -/

variable (g : SurfaceMetric)

/-- The determinant `EG - F²`. -/
def W (p : ℝ × ℝ) : ℝ := g.E p * g.G p - g.F p ^ 2

/-- The scalar product of the tangent vectors `y₁U + y₂V` and `z₁U + z₂V` at `p`. -/
def dot (p y z : ℝ × ℝ) : ℝ :=
  g.E p * (y.1 * z.1) + g.F p * (y.1 * z.2 + y.2 * z.1) + g.G p * (y.2 * z.2)

/-- The tangent vector whose products with `U` and `V` are `a` and `b`. -/
noncomputable def raise (p : ℝ × ℝ) (a b : ℝ) : ℝ × ℝ :=
  ((g.G p * a - g.F p * b) / g.W p, (g.E p * b - g.F p * a) / g.W p)

private theorem dot_raise {p : ℝ × ℝ} (h : g.W p ≠ 0) (a b : ℝ) (z : ℝ × ℝ) :
    g.dot p (g.raise p a b) z = z.1 * a + z.2 * b := by
  unfold dot raise
  field_simp
  unfold W
  ring

private theorem dot_comm (p y z : ℝ × ℝ) : g.dot p y z = g.dot p z y := by unfold dot; ring

/-- The Christoffel symbols `∇_U U`, from the metric. -/
noncomputable def nUU (p : ℝ × ℝ) : ℝ × ℝ :=
  g.raise p (dU g.E p / 2) (dU g.F p - dV g.E p / 2)

/-- The Christoffel symbols `∇_U V = ∇_V U`. -/
noncomputable def nUV (p : ℝ × ℝ) : ℝ × ℝ := g.raise p (dV g.E p / 2) (dU g.G p / 2)

/-- The Christoffel symbols `∇_V V`. -/
noncomputable def nVV (p : ℝ × ℝ) : ℝ × ℝ :=
  g.raise p (dV g.F p - dU g.G p / 2) (dV g.G p / 2)

/-- A tangent vector is known when its products with `U` and `V` are known. -/
theorem raise_dot {p : ℝ × ℝ} (h : g.W p ≠ 0) (z : ℝ × ℝ) :
    g.raise p (g.dot p z (1, 0)) (g.dot p z (0, 1)) = z := by
  ext
  · simp only [raise, dot]
    rw [div_eq_iff h]
    unfold W
    ring
  · simp only [raise, dot]
    rw [div_eq_iff h]
    unfold W
    ring

/-- **The metric determines the connection** (§4.C; Pinkall & Gross, Theorem 9.10). Let `a`, `b`,
`c` stand for `∇_U U`, `∇_U V = ∇_V U` and `∇_V V` at a point. If scalar products are
differentiated like products, that is, if the six derivatives of `E = ⟨U, U⟩`, `F = ⟨U, V⟩`, `G =
⟨V, V⟩` are as below, then `a`, `b`, `c` are the vectors `nUU`, `nUV`, `nVV` computed from the
metric. -/
theorem christoffel {p : ℝ × ℝ} (h : g.W p ≠ 0) {a b c : ℝ × ℝ}
    (hEu : dU g.E p = 2 * g.dot p a (1, 0)) (hEv : dV g.E p = 2 * g.dot p b (1, 0))
    (hFu : dU g.F p = g.dot p a (0, 1) + g.dot p b (1, 0))
    (hFv : dV g.F p = g.dot p b (0, 1) + g.dot p c (1, 0))
    (hGu : dU g.G p = 2 * g.dot p b (0, 1)) (hGv : dV g.G p = 2 * g.dot p c (0, 1)) :
    a = g.nUU p ∧ b = g.nUV p ∧ c = g.nVV p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nUU, ← g.raise_dot h a, hEu, hFu, hEv]
    congr 1 <;> ring
  · rw [nUV, ← g.raise_dot h b, hEv, hGu]
    congr 1 <;> ring
  · rw [nVV, ← g.raise_dot h c, hFv, hGu, hGv]
    congr 1 <;> ring

/-- The covariant derivative of the field `Z₁U + Z₂V` in the direction `U`. -/
noncomputable def nablaU (Z : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  dU Z p + (Z p).1 • g.nUU p + (Z p).2 • g.nUV p

/-- The covariant derivative in the direction `V`. -/
noncomputable def nablaV (Z : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  dV Z p + (Z p).1 • g.nUV p + (Z p).2 • g.nVV p

/-- **The Gaussian curvature of a metric** (§4.E), read from the metric alone by Gauss's equation:
`K = ⟨∇_U ∇_V V - ∇_V ∇_U V, U⟩ / (EG - F²)`. For a surface in space this is the product of its
principal curvatures: `egregium`. -/
noncomputable def K (p : ℝ × ℝ) : ℝ :=
  g.dot p (g.nablaU (g.nablaV fun _ => (0, 1)) p - g.nablaV (g.nablaU fun _ => (0, 1)) p)
    (1, 0) / g.W p

private theorem nablaV_V (p : ℝ × ℝ) : g.nablaV (fun _ => (0, 1)) p = g.nVV p := by
  simp [nablaV, dV]

private theorem nablaU_V (p : ℝ × ℝ) : g.nablaU (fun _ => (0, 1)) p = g.nUV p := by
  simp [nablaU, dU]

private theorem nablaV_U (p : ℝ × ℝ) : g.nablaV (fun _ => (1, 0)) p = g.nUV p := by
  simp [nablaV, dV]

/-- **No torsion** (§4.B): `∇_U V = ∇_V U`. -/
theorem torsion_free (p : ℝ × ℝ) :
    g.nablaU (fun _ => (0, 1)) p = g.nablaV (fun _ => (1, 0)) p := by
  rw [nablaU_V, nablaV_U]

/-- **The connection keeps the metric** (§4.B): `d_U⟨Y, Z⟩ = ⟨∇_U Y, Z⟩ + ⟨Y, ∇_U Z⟩` for all
differentiable fields. -/
theorem compatible_U {p : ℝ × ℝ} (hE : DifferentiableAt ℝ g.E p) (hF : DifferentiableAt ℝ g.F p)
    (hG : DifferentiableAt ℝ g.G p) (hW : g.W p ≠ 0) {Y Z : ℝ × ℝ → ℝ × ℝ}
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p) :
    dU (fun q => g.dot q (Y q) (Z q)) p =
      g.dot p (g.nablaU Y p) (Z p) + g.dot p (Y p) (g.nablaU Z p) := by
  have hY1 := hY.hasFDerivAt.fst
  have hY2 := hY.hasFDerivAt.snd
  have hZ1 := hZ.hasFDerivAt.fst
  have hZ2 := hZ.hasFDerivAt.snd
  have h := ((hE.hasFDerivAt.mul (hY1.mul hZ1)).add
    (hF.hasFDerivAt.mul ((hY1.mul hZ2).add (hY2.mul hZ1)))).add
    (hG.hasFDerivAt.mul (hY2.mul hZ2))
  have h1 : dU (fun q => g.dot q (Y q) (Z q)) p = _ := congrArg (fun L => L (1, 0)) h.fderiv
  have e1 := g.dot_raise hW (dU g.E p / 2) (dU g.F p - dV g.E p / 2)
  have e2 := g.dot_raise hW (dV g.E p / 2) (dU g.G p / 2)
  rw [h1]
  have k1 : g.dot p (g.nablaU Y p) (Z p) = g.dot p (dU Y p) (Z p) +
      (Y p).1 * g.dot p (g.nUU p) (Z p) + (Y p).2 * g.dot p (g.nUV p) (Z p) := by
    simp only [nablaU, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have k2 : g.dot p (Y p) (g.nablaU Z p) = g.dot p (dU Z p) (Y p) +
      (Z p).1 * g.dot p (g.nUU p) (Y p) + (Z p).2 * g.dot p (g.nUV p) (Y p) := by
    simp only [nablaU, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [k1, k2, nUU, nUV, e1, e2, e1, e2]
  simp [dot, dU, dV]
  ring

/-- The same rule in the direction `V`. -/
theorem compatible_V {p : ℝ × ℝ} (hE : DifferentiableAt ℝ g.E p) (hF : DifferentiableAt ℝ g.F p)
    (hG : DifferentiableAt ℝ g.G p) (hW : g.W p ≠ 0) {Y Z : ℝ × ℝ → ℝ × ℝ}
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p) :
    dV (fun q => g.dot q (Y q) (Z q)) p =
      g.dot p (g.nablaV Y p) (Z p) + g.dot p (Y p) (g.nablaV Z p) := by
  have hY1 := hY.hasFDerivAt.fst
  have hY2 := hY.hasFDerivAt.snd
  have hZ1 := hZ.hasFDerivAt.fst
  have hZ2 := hZ.hasFDerivAt.snd
  have h := ((hE.hasFDerivAt.mul (hY1.mul hZ1)).add
    (hF.hasFDerivAt.mul ((hY1.mul hZ2).add (hY2.mul hZ1)))).add
    (hG.hasFDerivAt.mul (hY2.mul hZ2))
  have h1 : dV (fun q => g.dot q (Y q) (Z q)) p = _ := congrArg (fun L => L (0, 1)) h.fderiv
  have e1 := g.dot_raise hW (dV g.E p / 2) (dU g.G p / 2)
  have e2 := g.dot_raise hW (dV g.F p - dU g.G p / 2) (dV g.G p / 2)
  rw [h1]
  have k1 : g.dot p (g.nablaV Y p) (Z p) = g.dot p (dV Y p) (Z p) +
      (Y p).1 * g.dot p (g.nUV p) (Z p) + (Y p).2 * g.dot p (g.nVV p) (Z p) := by
    simp only [nablaV, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have k2 : g.dot p (Y p) (g.nablaV Z p) = g.dot p (dV Z p) (Y p) +
      (Z p).1 * g.dot p (g.nUV p) (Y p) + (Z p).2 * g.dot p (g.nVV p) (Y p) := by
    simp only [nablaV, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [k1, k2, nUV, nVV, e1, e2, e1, e2]
  simp [dot, dU, dV]
  ring

private theorem nablaU_U (p : ℝ × ℝ) : g.nablaU (fun _ => (1, 0)) p = g.nUU p := by
  simp [nablaU, dU]

private theorem differentiableAt_raise {p : ℝ × ℝ} (hE : DifferentiableAt ℝ g.E p)
    (hF : DifferentiableAt ℝ g.F p) (hG : DifferentiableAt ℝ g.G p) (hW : g.W p ≠ 0)
    {a b : ℝ × ℝ → ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    DifferentiableAt ℝ (fun q => g.raise q (a q) (b q)) p := by
  have h : DifferentiableAt ℝ g.W p := (hE.mul hG).sub (hF.pow 2)
  unfold raise
  fun_prop (disch := exact hW)

/-- **Gauss's formula for the curvature**, with the products `⟨∇_i ∂_j, ∂_k⟩` of the lesson: only
the first and second derivatives of `E`, `F`, `G` enter. -/
theorem gauss_formula {p : ℝ × ℝ} (hE : ContDiffAt ℝ 2 g.E p) (hF : ContDiffAt ℝ 2 g.F p)
    (hG : ContDiffAt ℝ 2 g.G p) (hW : g.W p ≠ 0) :
    g.K p * g.W p = dU (fun q => dV g.F q - dU g.G q / 2) p - dV (fun q => dV g.E q / 2) p
      - g.dot p (g.nVV p) (g.nUU p) + g.dot p (g.nUV p) (g.nUV p) := by
  have dE := hE.differentiableAt (by norm_num)
  have dF := hF.differentiableAt (by norm_num)
  have dG := hG.differentiableAt (by norm_num)
  have hWn : ∀ᶠ q in 𝓝 p, g.W q ≠ 0 :=
    ((hE.continuousAt.mul hG.continuousAt).sub (hF.continuousAt.pow 2)).eventually_ne hW
  have c1 : (1 : ℕ∞) + 1 ≤ 2 := by norm_num
  have dEv := (contDiffAt_dV (n := 2) (m := 1) hE c1).differentiableAt (by norm_num)
  have dFv := (contDiffAt_dV (n := 2) (m := 1) hF c1).differentiableAt (by norm_num)
  have dGu := (contDiffAt_dU (n := 2) (m := 1) hG c1).differentiableAt (by norm_num)
  have dGv := (contDiffAt_dV (n := 2) (m := 1) hG c1).differentiableAt (by norm_num)
  have d1 : DifferentiableAt ℝ g.nVV p :=
    g.differentiableAt_raise dE dF dG hW (by fun_prop) (by fun_prop)
  have d2 : DifferentiableAt ℝ g.nUV p :=
    g.differentiableAt_raise dE dF dG hW (by fun_prop) (by fun_prop)
  have e1 := g.compatible_U dE dF dG hW d1 (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
  have e2 := g.compatible_V dE dF dG hW d2 (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
  rw [nablaU_U] at e1
  rw [nablaV_U] at e2
  have f1 : (fun q => g.dot q (g.nVV q) (1, 0)) =ᶠ[𝓝 p] fun q => dV g.F q - dU g.G q / 2 := by
    filter_upwards [hWn] with q hq
    simp [nVV, g.dot_raise hq]
  have f2 : (fun q => g.dot q (g.nUV q) (1, 0)) =ᶠ[𝓝 p] fun q => dV g.E q / 2 := by
    filter_upwards [hWn] with q hq
    simp [nUV, g.dot_raise hq]
  rw [dU_congr f1] at e1
  rw [dV_congr f2] at e2
  have hK : g.K p * g.W p =
      g.dot p (g.nablaU g.nVV p) (1, 0) - g.dot p (g.nablaV g.nUV p) (1, 0) := by
    rw [K, div_mul_cancel₀ _ hW, funext g.nablaV_V, funext g.nablaU_V]
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hK]
  linarith

private theorem dU_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f k : ℝ × ℝ → V} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
    dU (fun q => f q + k q) p = dU f p + dU k p := by
  rw [dU, fderiv_fun_add hf hk]; rfl

private theorem dV_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f k : ℝ × ℝ → V} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hk : DifferentiableAt ℝ k p) :
    dV (fun q => f q + k q) p = dV f p + dV k p := by
  rw [dV, fderiv_fun_add hf hk]; rfl

/-- The metric is regular at `p`: its coefficients are of the class `C²` and it is positive
definite. -/
def Regular (p : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ 2 g.E p ∧ ContDiffAt ℝ 2 g.F p ∧ ContDiffAt ℝ 2 g.G p ∧ 0 < g.E p ∧ 0 < g.W p

/-- The field `∇_U∇_V Z - ∇_V∇_U Z`: the defect of the order of two covariant derivatives. -/
noncomputable def commutator (Z : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  g.nablaU (g.nablaV Z) p - g.nablaV (g.nablaU Z) p

private theorem eventually_regular {p : ℝ × ℝ} (h : g.Regular p) : ∀ᶠ q in 𝓝 p, g.Regular q := by
  obtain ⟨hE, hF, hG, h0, hW⟩ := h
  have cW : ContinuousAt g.W p := (hE.continuousAt.mul hG.continuousAt).sub (hF.continuousAt.pow 2)
  filter_upwards [hE.eventually (by simp), hF.eventually (by simp), hG.eventually (by simp),
    hE.continuousAt.eventually_const_lt h0, cW.eventually_const_lt hW] with q a b c d e
  exact ⟨a, b, c, d, e⟩

private theorem contDiffAt_symbols {p : ℝ × ℝ} (h : g.Regular p) :
    ContDiffAt ℝ 1 g.nUU p ∧ ContDiffAt ℝ 1 g.nUV p ∧ ContDiffAt ℝ 1 g.nVV p := by
  obtain ⟨hE, hF, hG, h0, hW⟩ := h
  have c1 : (1 : ℕ∞) + 1 ≤ 2 := by norm_num
  have cE : ContDiffAt ℝ 1 g.E p := hE.of_le (by norm_num)
  have cF : ContDiffAt ℝ 1 g.F p := hF.of_le (by norm_num)
  have cG : ContDiffAt ℝ 1 g.G p := hG.of_le (by norm_num)
  have cW : ContDiffAt ℝ 1 g.W p := (cE.mul cG).sub (cF.pow 2)
  have key : ∀ {a b : ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 a p → ContDiffAt ℝ 1 b p →
      ContDiffAt ℝ 1 (fun q => g.raise q (a q) (b q)) p := fun ha hb =>
    (((cG.mul ha).sub (cF.mul hb)).div cW hW.ne').prodMk
      (((cE.mul hb).sub (cF.mul ha)).div cW hW.ne')
  have cEu : ContDiffAt ℝ 1 (dU g.E) p := contDiffAt_dU (n := 2) (m := 1) hE c1
  have cEv : ContDiffAt ℝ 1 (dV g.E) p := contDiffAt_dV (n := 2) (m := 1) hE c1
  have cFu : ContDiffAt ℝ 1 (dU g.F) p := contDiffAt_dU (n := 2) (m := 1) hF c1
  have cFv : ContDiffAt ℝ 1 (dV g.F) p := contDiffAt_dV (n := 2) (m := 1) hF c1
  have cGu : ContDiffAt ℝ 1 (dU g.G) p := contDiffAt_dU (n := 2) (m := 1) hG c1
  have cGv : ContDiffAt ℝ 1 (dV g.G) p := contDiffAt_dV (n := 2) (m := 1) hG c1
  exact ⟨key (cEu.div_const 2) (cFu.sub (cEv.div_const 2)), key (cEv.div_const 2) (cGu.div_const 2),
    key (cFv.sub (cGu.div_const 2)) (cGv.div_const 2)⟩

private theorem contDiffAt_nabla {p : ℝ × ℝ} (h : g.Regular p) {Z : ℝ × ℝ → ℝ × ℝ}
    (hZ : ContDiffAt ℝ 2 Z p) :
    ContDiffAt ℝ 1 (g.nablaU Z) p ∧ ContDiffAt ℝ 1 (g.nablaV Z) p := by
  obtain ⟨c1, c2, c3⟩ := g.contDiffAt_symbols h
  have cZ : ContDiffAt ℝ 1 Z p := hZ.of_le (by norm_num)
  have dZu : ContDiffAt ℝ 1 (dU Z) p := contDiffAt_dU (n := 2) (m := 1) hZ (by norm_num)
  have dZv : ContDiffAt ℝ 1 (dV Z) p := contDiffAt_dV (n := 2) (m := 1) hZ (by norm_num)
  exact ⟨(dZu.add (cZ.fst.smul c1)).add (cZ.snd.smul c2),
    (dZv.add (cZ.fst.smul c2)).add (cZ.snd.smul c3)⟩

/-- The defect is skew: `⟨[∇_U, ∇_V] Y, Z⟩ = -⟨Y, [∇_U, ∇_V] Z⟩`, because the mixed second
derivatives of the function `⟨Y, Z⟩` are equal. -/
theorem commutator_skew {p : ℝ × ℝ} (h : g.Regular p) {Y Z : ℝ × ℝ → ℝ × ℝ}
    (hY : ContDiffAt ℝ 2 Y p)
    (hZ : ContDiffAt ℝ 2 Z p) :
    g.dot p (g.commutator Y p) (Z p) + g.dot p (Y p) (g.commutator Z p) = 0 := by
  have dif : ∀ {q}, g.Regular q → DifferentiableAt ℝ g.E q ∧ DifferentiableAt ℝ g.F q ∧
      DifferentiableAt ℝ g.G q ∧ g.W q ≠ 0 := fun h =>
    ⟨h.1.differentiableAt (by norm_num), h.2.1.differentiableAt (by norm_num),
      h.2.2.1.differentiableAt (by norm_num), h.2.2.2.2.ne'⟩
  have dY := hY.differentiableAt (by norm_num)
  have dZ := hZ.differentiableAt (by norm_num)
  have nY := g.contDiffAt_nabla h hY
  have nZ := g.contDiffAt_nabla h hZ
  have ev : ∀ᶠ q in 𝓝 p, g.Regular q ∧ ContDiffAt ℝ 2 Y q ∧ ContDiffAt ℝ 2 Z q :=
    (g.eventually_regular h).and ((hY.eventually (by simp)).and (hZ.eventually (by simp)))
  have cdot : ContDiffAt ℝ 2 (fun q => g.dot q (Y q) (Z q)) p := by
    obtain ⟨hE, hF, hG, -, -⟩ := h
    exact ((hE.mul (hY.fst.mul hZ.fst)).add
      (hF.mul ((hY.fst.mul hZ.snd).add (hY.snd.mul hZ.fst)))).add
      (hG.mul (hY.snd.mul hZ.snd))
  have ddot : ∀ {A B : ℝ × ℝ → ℝ × ℝ}, DifferentiableAt ℝ A p → DifferentiableAt ℝ B p →
      DifferentiableAt ℝ (fun q => g.dot q (A q) (B q)) p := by
    intro A B hA hB
    obtain ⟨d1, d2, d3, -⟩ := dif h
    unfold dot
    fun_prop
  obtain ⟨d1, d2, d3, d4⟩ := dif h
  have e := dU_dV_comm cdot
  rw [dU_congr (g := fun q => g.dot q (g.nablaV Y q) (Z q) + g.dot q (Y q) (g.nablaV Z q))
      (ev.mono fun q hq => by
        obtain ⟨a1, a2, a3, a4⟩ := dif hq.1
        exact g.compatible_V a1 a2 a3 a4 (hq.2.1.differentiableAt (by norm_num))
          (hq.2.2.differentiableAt (by norm_num))),
    dV_congr (g := fun q => g.dot q (g.nablaU Y q) (Z q) + g.dot q (Y q) (g.nablaU Z q))
      (ev.mono fun q hq => by
        obtain ⟨a1, a2, a3, a4⟩ := dif hq.1
        exact g.compatible_U a1 a2 a3 a4 (hq.2.1.differentiableAt (by norm_num))
          (hq.2.2.differentiableAt (by norm_num)))] at e
  have nYu := nY.1.differentiableAt (by norm_num)
  have nYv := nY.2.differentiableAt (by norm_num)
  have nZu := nZ.1.differentiableAt (by norm_num)
  have nZv := nZ.2.differentiableAt (by norm_num)
  rw [dU_add (ddot nYv dZ) (ddot dY nZv), dV_add (ddot nYu dZ) (ddot dY nZu),
    g.compatible_U d1 d2 d3 d4 nYv dZ, g.compatible_U d1 d2 d3 d4 dY nZv,
    g.compatible_V d1 d2 d3 d4 nYu dZ, g.compatible_V d1 d2 d3 d4 dY nZu] at e
  have s1 : g.dot p (g.commutator Y p) (Z p) =
      g.dot p (g.nablaU (g.nablaV Y) p) (Z p) - g.dot p (g.nablaV (g.nablaU Y) p) (Z p) := by
    simp only [commutator, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have s2 : g.dot p (Y p) (g.commutator Z p) =
      g.dot p (Y p) (g.nablaU (g.nablaV Z) p) - g.dot p (Y p) (g.nablaV (g.nablaU Z) p) := by
    simp only [commutator, dot, Prod.fst_sub, Prod.snd_sub]; ring
  rw [s1, s2]
  linarith

/-- The quarter turn `J` of the tangent plane, `⟨J z, x⟩ = dA(z, x)`. -/
noncomputable def quarter (p z : ℝ × ℝ) : ℝ × ℝ := g.raise p (-(√(g.W p) * z.2)) (√(g.W p) * z.1)

/-- **Gauss's equation for every field** (§4.E; Pinkall & Gross, Theorem 9.8):
`∇_U∇_V Z - ∇_V∇_U Z = -K dA(U, V) J Z`, with `dA(U, V) = √(EG - F²)`. -/
theorem gauss_commutator {p : ℝ × ℝ} (h : g.Regular p) {Z : ℝ × ℝ → ℝ × ℝ}
    (hZ : ContDiffAt ℝ 2 Z p) :
    g.nablaU (g.nablaV Z) p - g.nablaV (g.nablaU Z) p =
      -(g.K p * √(g.W p)) • g.quarter p (Z p) := by
  have hW := h.2.2.2.2
  have cU : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))) p := contDiffAt_const
  have cV : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ))) p := contDiffAt_const
  have hK : g.dot p (g.commutator (fun _ => (0, 1)) p) (1, 0) = g.K p * g.W p := by
    rw [K, div_mul_cancel₀ _ hW.ne']; rfl
  have k1 := g.commutator_skew h hZ cU
  have k2 := g.commutator_skew h hZ cV
  have k3 := g.commutator_skew h cU cU
  have k4 := g.commutator_skew h cV cV
  have k5 := g.commutator_skew h cU cV
  have hs : √(g.W p) * √(g.W p) = g.W p := mul_self_sqrt hW.le
  change g.commutator Z p = _
  rw [← g.raise_dot hW.ne' (g.commutator Z p)]
  have e1 : g.dot p (g.commutator Z p) (1, 0) = (Z p).2 * (g.K p * g.W p) := by
    rw [← hK]
    simp only [dot] at k1 k3 k5 ⊢
    linear_combination k1 - (Z p).1 / 2 * k3 - (Z p).2 * k5
  have e2 : g.dot p (g.commutator Z p) (0, 1) = -((Z p).1 * (g.K p * g.W p)) := by
    rw [← hK]
    simp only [dot] at k2 k4 k5 ⊢
    linear_combination k2 - (Z p).2 / 2 * k4
  rw [e1, e2]
  ext
  · simp only [quarter, raise, Prod.smul_fst, smul_eq_mul]
    rw [← mul_div_assoc]
    congr 1
    linear_combination -(g.K p * (g.G p * (Z p).2 + g.F p * (Z p).1)) * hs
  · simp only [quarter, raise, Prod.smul_snd, smul_eq_mul]
    rw [← mul_div_assoc]
    congr 1
    linear_combination (g.K p * (g.E p * (Z p).1 + g.F p * (Z p).2)) * hs

/-! ## A conformal metric -/

/-- The metric `L (du² + dv²)`. -/
def conformal (L : ℝ × ℝ → ℝ) : SurfaceMetric := ⟨L, fun _ => 0, L⟩

/-- **The curvature of `L (du² + dv²)`** from its Christoffel symbols: Liouville's formula. -/
theorem K_conformal {L : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hL : ContDiffAt ℝ 2 L p) (h0 : L p ≠ 0) :
    (conformal L).K p = -(1 / (2 * L p)) *
      ((dU (dU L) p * L p - dU L p ^ 2) / L p ^ 2 +
        (dV (dV L) p * L p - dV L p ^ 2) / L p ^ 2) := by
  have hW : (conformal L).W p ≠ 0 := by simp [W, conformal, h0]
  have h := (conformal L).gauss_formula (p := p) hL contDiffAt_const hL hW
  have e1 : dU (fun q => dV (conformal L).F q - dU (conformal L).G q / 2) p =
      -(dU (dU L) p / 2) := by
    have : (fun q => dV (conformal L).F q - dU (conformal L).G q / 2) =
        fun q => (-1 / 2 : ℝ) • dU L q := by
      ext q; simp [conformal, dV]; ring
    have d := (contDiffAt_dU (n := 2) (m := 1) hL (by norm_num)).differentiableAt (by norm_num)
    rw [this, dU, fderiv_fun_const_smul d]
    simp [dU]; ring
  have e2 : dV (fun q => dV (conformal L).E q / 2) p = dV (dV L) p / 2 := by
    have : (fun q => dV (conformal L).E q / 2) = fun q => (1 / 2 : ℝ) • dV L q := by
      ext q; simp [conformal]; ring
    have d := (contDiffAt_dV (n := 2) (m := 1) hL (by norm_num)).differentiableAt (by norm_num)
    rw [this, dV, fderiv_fun_const_smul d]
    simp [dV]; ring
  rw [e1, e2] at h
  have hK : (conformal L).K p = (conformal L).K p * (conformal L).W p / (conformal L).W p := by
    field_simp
  rw [hK, h]
  have hz : dU (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by simp [dU]
  have hz' : dV (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by simp [dV]
  simp only [nVV, nUU, nUV, raise, dot, W, conformal, hz, hz']
  field_simp
  ring

private theorem dU_comp {h : ℝ → ℝ} {h' : ℝ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hh : HasDerivAt h h' (f q))
    (hf : DifferentiableAt ℝ f q) : dU (fun x => h (f x)) q = h' * dU f q := by
  have : fderiv ℝ (fun x => h (f x)) q = h' • fderiv ℝ f q :=
    (hh.comp_hasFDerivAt q hf.hasFDerivAt).fderiv
  simp [dU, this]

private theorem dV_comp {h : ℝ → ℝ} {h' : ℝ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hh : HasDerivAt h h' (f q))
    (hf : DifferentiableAt ℝ f q) : dV (fun x => h (f x)) q = h' * dV f q := by
  have : fderiv ℝ (fun x => h (f x)) q = h' • fderiv ℝ f q :=
    (hh.comp_hasFDerivAt q hf.hasFDerivAt).fderiv
  simp [dV, this]

private theorem dU_mul {f k : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hk : DifferentiableAt ℝ k q) :
    dU (fun x => f x * k x) q = dU f q * k q + f q * dU k q := by
  have : fderiv ℝ (fun x => f x * k x) q = f q • fderiv ℝ k q + k q • fderiv ℝ f q :=
    (hf.hasFDerivAt.mul hk.hasFDerivAt).fderiv
  simp [dU, this]
  ring

private theorem dV_mul {f k : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hk : DifferentiableAt ℝ k q) :
    dV (fun x => f x * k x) q = dV f q * k q + f q * dV k q := by
  have : fderiv ℝ (fun x => f x * k x) q = f q • fderiv ℝ k q + k q • fderiv ℝ f q :=
    (hf.hasFDerivAt.mul hk.hasFDerivAt).fderiv
  simp [dV, this]
  ring

private theorem eventually_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
  filter_upwards [hf.eventually (by simp)] with q hq
  exact hq.differentiableAt (by norm_num)

private theorem dU_dU_log {l : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hl : ContDiffAt ℝ 2 l p) (h0 : l p ≠ 0) :
    dU (dU fun q => log (l q)) p = -(l p ^ 2)⁻¹ * dU l p * dU l p + (l p)⁻¹ * dU (dU l) p := by
  have hd := hl.differentiableAt (by norm_num)
  have hu := (contDiffAt_dU (n := 2) (m := 1) hl (by norm_num)).differentiableAt (by norm_num)
  have hn : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ l q ∧ l q ≠ 0 :=
    (eventually_differentiableAt hl).and (hl.continuousAt.eventually_ne h0)
  have hi : DifferentiableAt ℝ (fun q => (l q)⁻¹) p := by fun_prop (disch := exact h0)
  rw [dU_congr (g := fun q => (l q)⁻¹ * dU l q)
    (hn.mono fun q hq => dU_comp (hasDerivAt_log hq.2) hq.1), dU_mul hi hu,
    dU_comp (hasDerivAt_inv h0) hd]

private theorem dV_dV_log {l : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hl : ContDiffAt ℝ 2 l p) (h0 : l p ≠ 0) :
    dV (dV fun q => log (l q)) p = -(l p ^ 2)⁻¹ * dV l p * dV l p + (l p)⁻¹ * dV (dV l) p := by
  have hd := hl.differentiableAt (by norm_num)
  have hv := (contDiffAt_dV (n := 2) (m := 1) hl (by norm_num)).differentiableAt (by norm_num)
  have hn : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ l q ∧ l q ≠ 0 :=
    (eventually_differentiableAt hl).and (hl.continuousAt.eventually_ne h0)
  have hi : DifferentiableAt ℝ (fun q => (l q)⁻¹) p := by fun_prop (disch := exact h0)
  rw [dV_congr (g := fun q => (l q)⁻¹ * dV l q)
    (hn.mono fun q hq => dV_comp (hasDerivAt_log hq.2) hq.1), dV_mul hi hv,
    dV_comp (hasDerivAt_inv h0) hd]

/-- **Liouville's formula** `K = -Δ ln L / (2 L)` for the metric `L (du² + dv²)`. -/
theorem K_liouville {L : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hL : ContDiffAt ℝ 2 L p) (h0 : L p ≠ 0) :
    (conformal L).K p =
      -(1 / (2 * L p)) * (dU (dU fun q => log (L q)) p + dV (dV fun q => log (L q)) p) := by
  rw [K_conformal hL h0, dU_dU_log hL h0, dV_dV_log hL h0]
  field_simp
  ring

/-- **The curvature of `λ² (du² + dv²)`** is `-Δ ln λ / λ²` (§4.G). -/
theorem K_conformal_log {l : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hl : ContDiffAt ℝ 2 l p) (h0 : 0 < l p) :
    (conformal fun q => l q ^ 2).K p =
      -(dU (dU fun q => log (l q)) p + dV (dV fun q => log (l q)) p) / l p ^ 2 := by
  have hd := hl.differentiableAt (by norm_num)
  have hu := (contDiffAt_dU (n := 2) (m := 1) hl (by norm_num)).differentiableAt (by norm_num)
  have hv := (contDiffAt_dV (n := 2) (m := 1) hl (by norm_num)).differentiableAt (by norm_num)
  have hn := eventually_differentiableAt hl
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have htwo : HasDerivAt (fun y : ℝ => 2 * y) 2 (l p) := by
    simpa using (hasDerivAt_id (l p)).const_mul 2
  have a1 : dU (fun q => l q ^ 2) p = 2 * l p * dU l p := dU_comp (hsq _) hd
  have a2 : dV (fun q => l q ^ 2) p = 2 * l p * dV l p := dV_comp (hsq _) hd
  have b1 : dU (dU fun q => l q ^ 2) p = 2 * dU l p * dU l p + 2 * l p * dU (dU l) p := by
    rw [dU_congr (g := fun q => 2 * l q * dU l q)
      (hn.mono fun q hq => dU_comp (hsq _) hq), dU_mul (by fun_prop) hu, dU_comp htwo hd]
  have b2 : dV (dV fun q => l q ^ 2) p = 2 * dV l p * dV l p + 2 * l p * dV (dV l) p := by
    rw [dV_congr (g := fun q => 2 * l q * dV l q)
      (hn.mono fun q hq => dV_comp (hsq _) hq), dV_mul (by fun_prop) hv, dV_comp htwo hd]
  rw [K_conformal (hl.pow 2) (by positivity), a1, a2, b1, b2, dU_dU_log hl h0.ne',
    dV_dV_log hl h0.ne']
  have := h0.ne'
  field_simp
  ring

/-! ## Surfaces in space: Gauss's equation and the Theorema Egregium -/

section Surface
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem dU_inner {X Y : ℝ × ℝ → H} {q : ℝ × ℝ} (hX : DifferentiableAt ℝ X q)
    (hY : DifferentiableAt ℝ Y q) :
    dU (fun x => ⟪X x, Y x⟫_ℝ) q = ⟪dU X q, Y q⟫_ℝ + ⟪X q, dU Y q⟫_ℝ := by
  rw [dU, fderiv_inner_apply ℝ hX hY, add_comm]; rfl

private theorem dV_inner {X Y : ℝ × ℝ → H} {q : ℝ × ℝ} (hX : DifferentiableAt ℝ X q)
    (hY : DifferentiableAt ℝ Y q) :
    dV (fun x => ⟪X x, Y x⟫_ℝ) q = ⟪dV X q, Y q⟫_ℝ + ⟪X q, dV Y q⟫_ℝ := by
  rw [dV, fderiv_inner_apply ℝ hX hY, add_comm]; rfl

/-- The metric that a patch `f(u, v)` of a surface takes from the space around it. -/
noncomputable def ofPatch (f : ℝ × ℝ → H) : SurfaceMetric :=
  ⟨fun q => ⟪dU f q, dU f q⟫_ℝ, fun q => ⟪dU f q, dV f q⟫_ℝ, fun q => ⟪dV f q, dV f q⟫_ℝ⟩

/-- The part of a vector `a` that is normal to the surface. -/
noncomputable def normalPart (f : ℝ × ℝ → H) (p : ℝ × ℝ) (a : H) : H :=
  a - ((ofPatch f).raise p ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ).1 • dU f p
    - ((ofPatch f).raise p ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ).2 • dV f p

private theorem inner_normalPart {f : ℝ × ℝ → H} {p : ℝ × ℝ} (hW : (ofPatch f).W p ≠ 0) (a b : H) :
    ⟪normalPart f p a, normalPart f p b⟫_ℝ = ⟪a, b⟫_ℝ -
      (ofPatch f).dot p ((ofPatch f).raise p ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ)
        ((ofPatch f).raise p ⟪b, dU f p⟫_ℝ ⟪b, dV f p⟫_ℝ) := by
  set s := (ofPatch f).raise p ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ with hs
  set t := (ofPatch f).raise p ⟪b, dU f p⟫_ℝ ⟪b, dV f p⟫_ℝ with ht
  have h1 := (ofPatch f).dot_raise hW ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ t
  have h2 := (ofPatch f).dot_raise hW ⟪b, dU f p⟫_ℝ ⟪b, dV f p⟫_ℝ s
  rw [← hs] at h1
  rw [← ht, dot_comm] at h2
  have h3 : (ofPatch f).dot p s t = ⟪dU f p, dU f p⟫_ℝ * (s.1 * t.1) +
      ⟪dU f p, dV f p⟫_ℝ * (s.1 * t.2 + s.2 * t.1) + ⟪dV f p, dV f p⟫_ℝ * (s.2 * t.2) := rfl
  simp only [normalPart, ← hs, ← ht, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm b (dU f p), real_inner_comm b (dV f p), real_inner_comm (dU f p) (dV f p)]
  linarith

/-- **Gauss's equation** (§4.E), for a surface in a Euclidean space of any dimension: the
curvature that is read from the metric is `⟨II(U, U), II(V, V)⟩ - |II(U, V)|²` over `EG - F²`,
where `II` is the normal part of the second derivatives. -/
theorem gauss_equation {f : ℝ × ℝ → H} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 3 f p)
    (hW : (ofPatch f).W p ≠ 0) :
    (ofPatch f).K p * (ofPatch f).W p =
      ⟪normalPart f p (dU (dU f) p), normalPart f p (dV (dV f) p)⟫_ℝ -
        ⟪normalPart f p (dU (dV f) p), normalPart f p (dU (dV f) p)⟫_ℝ := by
  have h2 : ContDiffAt ℝ 2 f p := hf.of_le (by norm_num)
  have n2 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q := h2.eventually (by simp)
  have cU : ContDiffAt ℝ 2 (dU f) p := contDiffAt_dU (n := 3) (m := 2) hf (by norm_num)
  have cV : ContDiffAt ℝ 2 (dV f) p := contDiffAt_dV (n := 3) (m := 2) hf (by norm_num)
  have dUq : ∀ {q}, ContDiffAt ℝ 2 f q → DifferentiableAt ℝ (dU f) q := fun h =>
    (contDiffAt_dU (n := 2) (m := 1) h (by norm_num)).differentiableAt (by norm_num)
  have dVq : ∀ {q}, ContDiffAt ℝ 2 f q → DifferentiableAt ℝ (dV f) q := fun h =>
    (contDiffAt_dV (n := 2) (m := 1) h (by norm_num)).differentiableAt (by norm_num)
  have dd : ∀ {k : ℝ × ℝ → H}, ContDiffAt ℝ 2 k p →
      DifferentiableAt ℝ (dU k) p ∧ DifferentiableAt ℝ (dV k) p := fun h =>
    ⟨(contDiffAt_dU (n := 2) (m := 1) h (by norm_num)).differentiableAt (by norm_num),
      (contDiffAt_dV (n := 2) (m := 1) h (by norm_num)).differentiableAt (by norm_num)⟩
  -- the products of the lesson, near `p`
  have a1 : ∀ {q}, ContDiffAt ℝ 2 f q → dU (ofPatch f).E q / 2 = ⟪dU (dU f) q, dU f q⟫_ℝ := by
    intro q h
    rw [ofPatch, dU_inner (dUq h) (dUq h), real_inner_comm (dU f q)]; ring
  have a2 : ∀ {q}, ContDiffAt ℝ 2 f q → dV (ofPatch f).E q / 2 = ⟪dU (dV f) q, dU f q⟫_ℝ := by
    intro q h
    rw [ofPatch, dV_inner (dUq h) (dUq h), ← dU_dV_comm h, real_inner_comm (dU f q)]; ring
  have a3 : ∀ {q}, ContDiffAt ℝ 2 f q → dU (ofPatch f).G q / 2 = ⟪dU (dV f) q, dV f q⟫_ℝ := by
    intro q h
    rw [ofPatch, dU_inner (dVq h) (dVq h), real_inner_comm (dV f q)]; ring
  have a4 : ∀ {q}, ContDiffAt ℝ 2 f q → dV (ofPatch f).G q / 2 = ⟪dV (dV f) q, dV f q⟫_ℝ := by
    intro q h
    rw [ofPatch, dV_inner (dVq h) (dVq h), real_inner_comm (dV f q)]; ring
  have a5 : ∀ {q}, ContDiffAt ℝ 2 f q →
      dU (ofPatch f).F q - dV (ofPatch f).E q / 2 = ⟪dU (dU f) q, dV f q⟫_ℝ := by
    intro q h
    rw [a2 h, ofPatch, dU_inner (dUq h) (dVq h), real_inner_comm (dU f q)]; ring
  have a6 : ∀ {q}, ContDiffAt ℝ 2 f q →
      dV (ofPatch f).F q - dU (ofPatch f).G q / 2 = ⟪dV (dV f) q, dU f q⟫_ℝ := by
    intro q h
    rw [a3 h, ofPatch, dV_inner (dUq h) (dVq h), ← dU_dV_comm h, real_inner_comm (dU f q)]; ring
  have h := (ofPatch f).gauss_formula (p := p) (cU.inner ℝ cU) (cU.inner ℝ cV) (cV.inner ℝ cV) hW
  rw [dU_congr (n2.mono fun q hq => a6 hq), dV_congr (n2.mono fun q hq => a2 hq),
    dU_inner (dd cV).2 (dUq h2), dV_inner (dd cV).1 (dUq h2), dU_dV_comm cV, ← dU_dV_comm h2] at h
  have b1 : (ofPatch f).nUU p =
      (ofPatch f).raise p ⟪dU (dU f) p, dU f p⟫_ℝ ⟪dU (dU f) p, dV f p⟫_ℝ := by
    rw [nUU, a1 h2, a5 h2]
  have b2 : (ofPatch f).nUV p =
      (ofPatch f).raise p ⟪dU (dV f) p, dU f p⟫_ℝ ⟪dU (dV f) p, dV f p⟫_ℝ := by
    rw [nUV, a2 h2, a3 h2]
  have b3 : (ofPatch f).nVV p =
      (ofPatch f).raise p ⟪dV (dV f) p, dU f p⟫_ℝ ⟪dV (dV f) p, dV f p⟫_ℝ := by
    rw [nVV, a4 h2, a6 h2]
  rw [h, inner_normalPart hW, inner_normalPart hW, ← b1, ← b2, ← b3,
    (ofPatch f).dot_comm p ((ofPatch f).nVV p), real_inner_comm (dU (dU f) p)]
  ring

/-- In a space of dimension three the normal part of a vector is its multiple of the unit normal. -/
theorem normalPart_eq {f : ℝ × ℝ → H} {p : ℝ × ℝ} (hH : Module.finrank ℝ H = 3)
    (hW : (ofPatch f).W p ≠ 0) {n : H} (hn : ‖n‖ = 1) (hu : ⟪n, dU f p⟫_ℝ = 0)
    (hv : ⟪n, dV f p⟫_ℝ = 0) (a : H) : normalPart f p a = ⟪a, n⟫_ℝ • n := by
  have hW' : ⟪dU f p, dU f p⟫_ℝ * ⟪dV f p, dV f p⟫_ℝ - ⟪dU f p, dV f p⟫_ℝ ^ 2 ≠ 0 := hW
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hu' : ⟪dU f p, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu
  have hv' : ⟪dV f p, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  -- `U`, `V`, `n` are independent, so they span the space
  have hli : LinearIndependent ℝ ![dU f p, dV f p, n] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have k3 := congrArg (fun x => ⟪x, n⟫_ℝ) hc
    have k1 := congrArg (fun x => ⟪x, dU f p⟫_ℝ) hc
    have k2 := congrArg (fun x => ⟪x, dV f p⟫_ℝ) hc
    simp only [inner_add_left, real_inner_smul_left, hu, hv, hu', hv', hnn, inner_zero_left,
      real_inner_comm (dU f p) (dV f p)] at k1 k2 k3
    have e1 : c 0 * (⟪dU f p, dU f p⟫_ℝ * ⟪dV f p, dV f p⟫_ℝ - ⟪dU f p, dV f p⟫_ℝ ^ 2) = 0 := by
      linear_combination ⟪dV f p, dV f p⟫_ℝ * k1 - ⟪dU f p, dV f p⟫_ℝ * k2
    have e2 : c 1 * (⟪dU f p, dU f p⟫_ℝ * ⟪dV f p, dV f p⟫_ℝ - ⟪dU f p, dV f p⟫_ℝ ^ 2) = 0 := by
      linear_combination ⟪dU f p, dU f p⟫_ℝ * k2 - ⟪dU f p, dV f p⟫_ℝ * k1
    intro i
    fin_cases i
    · exact (mul_eq_zero.mp e1).resolve_right hW'
    · exact (mul_eq_zero.mp e2).resolve_right hW'
    · simpa using k3
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hH])
  -- the difference is perpendicular to all three
  rw [← sub_eq_zero]
  set s := (ofPatch f).raise p ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ with hs
  have h1 := (ofPatch f).dot_raise hW ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ (1, 0)
  have h2 := (ofPatch f).dot_raise hW ⟪a, dU f p⟫_ℝ ⟪a, dV f p⟫_ℝ (0, 1)
  rw [← hs] at h1 h2
  simp only [dot, ofPatch] at h1 h2
  have hperp : ∀ x ∈ Submodule.span ℝ (Set.range ![dU f p, dV f p, n]),
      ⟪normalPart f p a - ⟪a, n⟫_ℝ • n, x⟫_ℝ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have g1 : ⟪normalPart f p a - ⟪a, n⟫_ℝ • n, dU f p⟫_ℝ = 0 := by
        simp only [normalPart, ← hs, inner_sub_left, real_inner_smul_left, hu,
          real_inner_comm (dU f p) (dV f p)]
        linarith
      have g2 : ⟪normalPart f p a - ⟪a, n⟫_ℝ • n, dV f p⟫_ℝ = 0 := by
        simp only [normalPart, ← hs, inner_sub_left, real_inner_smul_left, hv]
        linarith
      have g3 : ⟪normalPart f p a - ⟪a, n⟫_ℝ • n, n⟫_ℝ = 0 := by
        simp only [normalPart, ← hs, inner_sub_left, real_inner_smul_left, hu', hv', hnn]
        ring
      fin_cases i
      · exact g1
      · exact g2
      · exact g3
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  exact inner_self_eq_zero.mp (hperp _ (by rw [hspan]; trivial))

/-- **Theorema Egregium** (Gauss, 1827; §4.F). For a patch `f` of a surface in space with the unit
normal `n`, the curvature `(LN - M²)/(EG - F²)`, computed with the normal, is the curvature `K` of
its metric. -/
theorem egregium {f : ℝ × ℝ → H} {p : ℝ × ℝ} (hH : Module.finrank ℝ H = 3)
    (hf : ContDiffAt ℝ 3 f p) (hW : (ofPatch f).W p ≠ 0) {n : H} (hn : ‖n‖ = 1)
    (hu : ⟪n, dU f p⟫_ℝ = 0) (hv : ⟪n, dV f p⟫_ℝ = 0) :
    (⟪dU (dU f) p, n⟫_ℝ * ⟪dV (dV f) p, n⟫_ℝ - ⟪dU (dV f) p, n⟫_ℝ ^ 2) / (ofPatch f).W p =
      (ofPatch f).K p := by
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [div_eq_iff hW, gauss_equation hf hW, normalPart_eq hH hW hn hu hv,
    normalPart_eq hH hW hn hu hv, normalPart_eq hH hW hn hu hv]
  simp only [real_inner_smul_left, real_inner_smul_right, hnn]
  ring

end Surface

/-! ## The connection form and parallel transport -/

/-- `dU f` is the derivative along the coordinate line in the direction `U`. -/
theorem hasDerivAt_dU {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    {p : ℝ × ℝ} (h : DifferentiableAt ℝ f p) : HasDerivAt (fun t => f (t, p.2)) (dU f p) p.1 := by
  have h1 : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 h.hasFDerivAt h1

/-- `dV f` is the derivative along the coordinate line in the direction `V`. -/
theorem hasDerivAt_dV {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    {p : ℝ × ℝ} (h : DifferentiableAt ℝ f p) : HasDerivAt (fun t => f (p.1, t)) (dV f p) p.2 := by
  have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2 h.hasFDerivAt h1

/-- The chain rule along a path. -/
theorem hasDerivAt_along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {t : ℝ} (h : DifferentiableAt ℝ f (c t)) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => f (c s)) (c'.1 • dU f (c t) + c'.2 • dV f (c t)) t := by
  have h1 := h.hasFDerivAt.comp_hasDerivAt t hc
  have h2 : c' = c'.1 • ((1 : ℝ), (0 : ℝ)) + c'.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [h2, map_add, map_smul, map_smul] at h1
  simpa [dU, dV, Function.comp_def] using h1

/-- The tangent vector `z₁U + z₂V` as a complex number `⟨z, e₁⟩ + i⟨z, e₂⟩`: `e₁ = U / √E`, and
`e₂` is `e₁` turned by a right angle towards `V`. -/
noncomputable def frame (p z : ℝ × ℝ) : ℂ :=
  (((g.E p * z.1 + g.F p * z.2) / √(g.E p) : ℝ) : ℂ) +
    ((√(g.W p) / √(g.E p) * z.2 : ℝ) : ℂ) * Complex.I

/-- The frame is orthonormal: the square of the modulus is the metric. -/
theorem normSq_frame {p : ℝ × ℝ} (hE : 0 < g.E p) (hW : 0 < g.W p) (z : ℝ × ℝ) :
    Complex.normSq (g.frame p z) = g.dot p z z := by
  rw [frame, Complex.normSq_add_mul_I, div_pow, mul_pow, div_pow, sq_sqrt hE.le, sq_sqrt hW.le]
  have := hE.ne'
  unfold W dot
  field_simp
  ring

/-- The connection form `ω = ω₁ du + ω₂ dv` of the frame, `ω(X) = ⟨∇_X e₁, e₂⟩`: its first
coefficient. -/
noncomputable def om1 (p : ℝ × ℝ) : ℝ := √(g.W p) / g.E p * (g.nUU p).2

/-- The second coefficient of the connection form. -/
noncomputable def om2 (p : ℝ × ℝ) : ℝ := √(g.W p) / g.E p * (g.nUV p).2

/-- **`dω = -K dA`**: the turning of the frame around a small circuit is the curvature inside. -/
theorem d_omega {p : ℝ × ℝ} (hE : ContDiffAt ℝ 2 g.E p) (hF : ContDiffAt ℝ 2 g.F p)
    (hG : ContDiffAt ℝ 2 g.G p) (h0 : 0 < g.E p) (hW : 0 < g.W p) :
    ∃ a b : ℝ, HasDerivAt (fun t => g.om2 (t, p.2)) a p.1 ∧
      HasDerivAt (fun t => g.om1 (p.1, t)) b p.2 ∧ a - b = -(g.K p * √(g.W p)) := by
  have dE := hE.differentiableAt (by norm_num)
  have dF := hF.differentiableAt (by norm_num)
  have dG := hG.differentiableAt (by norm_num)
  have c1 : (1 : ℕ∞) + 1 ≤ 2 := by norm_num
  have dEu := (contDiffAt_dU (n := 2) (m := 1) hE c1).differentiableAt (by norm_num)
  have dEv := (contDiffAt_dV (n := 2) (m := 1) hE c1).differentiableAt (by norm_num)
  have dFu := (contDiffAt_dU (n := 2) (m := 1) hF c1).differentiableAt (by norm_num)
  have dFv := (contDiffAt_dV (n := 2) (m := 1) hF c1).differentiableAt (by norm_num)
  have dGu := (contDiffAt_dU (n := 2) (m := 1) hG c1).differentiableAt (by norm_num)
  have hs : 0 < √(g.W p) := sqrt_pos.mpr hW
  have hs2 : √(g.W p) ^ 2 = g.W p := sq_sqrt hW.le
  -- along the line in the direction `V`
  have v1 := ((((hasDerivAt_dV dE).mul (hasDerivAt_dV dG)).sub ((hasDerivAt_dV dF).pow 2)))
  have v2 := ((v1.sqrt (by exact hW.ne')).div (hasDerivAt_dV dE) h0.ne').mul
    ((((hasDerivAt_dV dE).mul ((hasDerivAt_dV dFu).sub ((hasDerivAt_dV dEv).div_const 2))).sub
      ((hasDerivAt_dV dF).mul ((hasDerivAt_dV dEu).div_const 2))).div v1 hW.ne')
  have u1 := ((((hasDerivAt_dU dE).mul (hasDerivAt_dU dG)).sub ((hasDerivAt_dU dF).pow 2)))
  have u2 := ((u1.sqrt (by exact hW.ne')).div (hasDerivAt_dU dE) h0.ne').mul
    ((((hasDerivAt_dU dE).mul ((hasDerivAt_dU dGu).div_const 2)).sub
      ((hasDerivAt_dU dF).mul ((hasDerivAt_dU dEv).div_const 2))).div u1 hW.ne')
  refine ⟨_, _, u2, v2, ?_⟩
  have hK : g.K p * √(g.W p) = g.K p * g.W p / √(g.W p) := by
    rw [eq_div_iff hs.ne', mul_assoc, ← sq, hs2]
  have k1 : dU (fun q => dV g.F q - dU g.G q / 2) p = dU (dV g.F) p - dU (dU g.G) p / 2 :=
    (((hasDerivAt_dU dFv).sub ((hasDerivAt_dU dGu).div_const 2)).unique
      (hasDerivAt_dU (f := fun q => dV g.F q - dU g.G q / 2) (by fun_prop))).symm
  have k2 : dV (fun q => dV g.E q / 2) p = dV (dV g.E) p / 2 :=
    (((hasDerivAt_dV dEv).div_const 2).unique
      (hasDerivAt_dV (f := fun q => dV g.E q / 2) (by fun_prop))).symm
  rw [hK, g.gauss_formula hE hF hG hW.ne', k1, k2, dU_dV_comm hE, dU_dV_comm hF]
  have hWs : g.W p = √(g.W p) ^ 2 := hs2.symm
  have hWe : g.E p * g.G p - g.F p ^ 2 = √(g.W p) ^ 2 := hs2.symm
  have hGe : g.G p = (√(g.W p) ^ 2 + g.F p ^ 2) / g.E p := by
    rw [eq_div_iff h0.ne', ← hWe]; ring
  simp only [nUU, nUV, nVV, raise, dot, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
    Prod.mk.eta, hWe]
  rw [sqrt_sq hs.le]
  generalize √(g.W p) = s at *
  rw [hWs, hGe]
  have hE0 := h0.ne'
  have hs0 := hs.ne'
  generalize g.E p = E at *
  generalize g.F p = F at *
  field_simp
  ring

/-- `Z(t)` is **parallel** along the path `c` with the velocity `c'`: its covariant derivative
`Z' + Γ(c', Z)` is zero at `t`. -/
def Parallel (c c' Z : ℝ → ℝ × ℝ) (t : ℝ) : Prop :=
  HasDerivAt Z (-((c' t).1 • ((Z t).1 • g.nUU (c t) + (Z t).2 • g.nUV (c t)) +
    (c' t).2 • ((Z t).1 • g.nUV (c t) + (Z t).2 • g.nVV (c t)))) t

/-- For the values `Y(c(t))` of a field on the surface this is `∇_{c'} Y = 0`. -/
theorem parallel_iff {c c' : ℝ → ℝ × ℝ} {Y : ℝ × ℝ → ℝ × ℝ} {t : ℝ} (hc : HasDerivAt c (c' t) t)
    (hY : DifferentiableAt ℝ Y (c t)) :
    g.Parallel c c' (fun s => Y (c s)) t ↔
      (c' t).1 • g.nablaU Y (c t) + (c' t).2 • g.nablaV Y (c t) = 0 := by
  have h := hasDerivAt_along hY hc
  have e : (c' t).1 • g.nablaU Y (c t) + (c' t).2 • g.nablaV Y (c t) =
      ((c' t).1 • dU Y (c t) + (c' t).2 • dV Y (c t)) -
        -((c' t).1 • ((Y (c t)).1 • g.nUU (c t) + (Y (c t)).2 • g.nUV (c t)) +
          (c' t).2 • ((Y (c t)).1 • g.nUV (c t) + (Y (c t)).2 • g.nVV (c t))) := by
    simp only [nablaU, nablaV]
    module
  rw [e, sub_eq_zero]
  exact ⟨fun k => h.unique k, fun k => by unfold Parallel; rw [← k]; exact h⟩

/-- **A parallel vector turns against the frame** at the rate `ω(c')`: in the frame, `ζ' = -iω(c')
ζ`. -/
theorem hasDerivAt_frame {c c' Z : ℝ → ℝ × ℝ} {t : ℝ} (hE : DifferentiableAt ℝ g.E (c t))
    (hF : DifferentiableAt ℝ g.F (c t)) (hG : DifferentiableAt ℝ g.G (c t)) (h0 : 0 < g.E (c t))
    (hW : 0 < g.W (c t)) (hc : HasDerivAt c (c' t) t) (hZ : g.Parallel c c' Z t) :
    HasDerivAt (fun s => g.frame (c s) (Z s))
      (-(Complex.I * ((c' t).1 * g.om1 (c t) + (c' t).2 * g.om2 (c t) : ℝ)) * g.frame (c t) (Z t))
      t := by
  have hE' := hasDerivAt_along hE hc
  have hF' := hasDerivAt_along hF hc
  have hG' := hasDerivAt_along hG hc
  have hW' := (hE'.mul hG').sub (hF'.pow 2)
  have z1 := hZ.fst
  have z2 := hZ.snd
  set w := (c' t).1 * g.om1 (c t) + (c' t).2 * g.om2 (c t) with hw
  have he : 0 < √(g.E (c t)) := sqrt_pos.mpr h0
  have hs : 0 < √(g.W (c t)) := sqrt_pos.mpr hW
  have he2 : g.E (c t) = √(g.E (c t)) ^ 2 := (sq_sqrt h0.le).symm
  have hs2 : g.W (c t) = √(g.W (c t)) ^ 2 := (sq_sqrt hW.le).symm
  have hGe : g.G (c t) = (√(g.W (c t)) ^ 2 + g.F (c t) ^ 2) / √(g.E (c t)) ^ 2 := by
    rw [← he2, ← hs2, eq_div_iff h0.ne']; unfold W; ring
  have x : HasDerivAt (fun s => (g.E (c s) * (Z s).1 + g.F (c s) * (Z s).2) / √(g.E (c s)))
      (w * (√(g.W (c t)) / √(g.E (c t)) * (Z t).2)) t := by
    refine (((hE'.mul z1).add (hF'.mul z2)).div (hE'.sqrt h0.ne') he.ne').congr_deriv ?_
    rw [hw]
    simp only [om1, om2, nUU, nUV, nVV, raise, Pi.add_apply, Pi.mul_apply, Prod.fst_neg,
      Prod.snd_neg,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    generalize √(g.W (c t)) = s at *
    generalize √(g.E (c t)) = e at *
    rw [hs2, hGe, he2]
    have hs0 := hs.ne'
    have he0 := he.ne'
    field_simp
    ring
  have y : HasDerivAt (fun s => √(g.W (c s)) / √(g.E (c s)) * (Z s).2)
      (-(w * ((g.E (c t) * (Z t).1 + g.F (c t) * (Z t).2) / √(g.E (c t))))) t := by
    refine (((hW'.sqrt hW.ne').div (hE'.sqrt h0.ne') he.ne').mul z2).congr_deriv ?_
    have hWe : g.E (c t) * g.G (c t) - g.F (c t) ^ 2 = √(g.W (c t)) ^ 2 := hs2
    rw [hw]
    simp only [om1, om2, nUU, nUV, nVV, raise, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
      Pi.pow_apply,
      Prod.snd_neg, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hWe]
    rw [sqrt_sq hs.le]
    generalize √(g.W (c t)) = s at *
    generalize √(g.E (c t)) = e at *
    rw [hs2, hGe, he2]
    have hs0 := hs.ne'
    have he0 := he.ne'
    field_simp
    ring
  have h := x.ofReal_comp.add (y.ofReal_comp.mul_const Complex.I)
  refine HasDerivAt.congr_deriv h ?_
  rw [frame]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The connection form of a regular metric is of class `C¹`. -/
theorem contDiffAt_om {p : ℝ × ℝ} (h : g.Regular p) :
    ContDiffAt ℝ 1 g.om1 p ∧ ContDiffAt ℝ 1 g.om2 p := by
  obtain ⟨hE, hF, hG, h0, hW⟩ := h
  have c1 : (1 : ℕ∞) + 1 ≤ 2 := by norm_num
  have cE : ContDiffAt ℝ 1 g.E p := hE.of_le (by norm_num)
  have cF : ContDiffAt ℝ 1 g.F p := hF.of_le (by norm_num)
  have cG : ContDiffAt ℝ 1 g.G p := hG.of_le (by norm_num)
  have cEu : ContDiffAt ℝ 1 (dU g.E) p := contDiffAt_dU (n := 2) (m := 1) hE c1
  have cEv : ContDiffAt ℝ 1 (dV g.E) p := contDiffAt_dV (n := 2) (m := 1) hE c1
  have cFu : ContDiffAt ℝ 1 (dU g.F) p := contDiffAt_dU (n := 2) (m := 1) hF c1
  have cGu : ContDiffAt ℝ 1 (dU g.G) p := contDiffAt_dU (n := 2) (m := 1) hG c1
  have cW : ContDiffAt ℝ 1 g.W p := (cE.mul cG).sub (cF.pow 2)
  have cr : ContDiffAt ℝ 1 (fun q => √(g.W q) / g.E q) p := (cW.sqrt hW.ne').div cE h0.ne'
  exact ⟨cr.mul (((cE.mul (cFu.sub (cEv.div_const 2))).sub
      (cF.mul (cEu.div_const 2))).div cW hW.ne'),
    cr.mul (((cE.mul (cGu.div_const 2)).sub (cF.mul (cEv.div_const 2))).div cW hW.ne')⟩

/-- The equation `ζ' = -iw(t) ζ` turns `ζ` by the integral of `w`. -/
theorem turn {w : ℝ → ℝ} {ζ : ℝ → ℂ} {a b : ℝ}
    (hw : ∀ t ∈ Set.uIcc a b, ∀ᶠ s in 𝓝 t, ContinuousAt w s)
    (hζ : ∀ t ∈ Set.uIcc a b, HasDerivAt ζ (-(Complex.I * w t) * ζ t) t) :
    ζ b = Complex.exp (-(Complex.I * (∫ t in a..b, w t : ℝ))) * ζ a := by
  have hc : ContinuousOn w (Set.uIcc a b) := fun t ht =>
    (hw t ht).self_of_nhds.continuousWithinAt
  have hW : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s => ∫ x in a..s, w x) (w t) t := by
    intro t ht
    refine intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Set.uIcc_subset_uIcc_left ht)).intervalIntegrable) ?_ (hw t ht).self_of_nhds
    exact ContinuousAt.stronglyMeasurableAtFilter isOpen_interior
      (fun x hx => interior_subset hx) t (mem_interior_iff_mem_nhds.mpr (hw t ht))
  set h : ℝ → ℂ := fun s => Complex.exp (Complex.I * (∫ x in a..s, w x : ℝ)) * ζ s with hh
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivWithinAt h 0 (Set.uIcc a b) t := by
    intro t ht
    have h1 := ((((hW t ht).ofReal_comp).const_mul Complex.I).cexp).mul (hζ t ht)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    ring
  have h2 := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (by simp)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
  simp only [hh, intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] at h2
  rw [← h2, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The integral of the connection form around a coordinate rectangle is minus the curvature
inside. -/
theorem circuit_omega {a₁ b₁ a₂ b₂ : ℝ}
    (hg : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, g.Regular p) :
    (∫ u in a₁..b₁, g.om1 (u, a₂)) + (∫ v in a₂..b₂, g.om2 (b₁, v)) - (∫ u in a₁..b₁, g.om1 (u, b₂))
        - (∫ v in a₂..b₂, g.om2 (a₁, v)) =
      -∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v)) := by
  have hsub : Set.Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Set.Ioo (min a₂ b₂) (max a₂ b₂) ⊆
      Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂ :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have c1 := fun p hp => (g.contDiffAt_om (hg p hp)).1
  have c2 := fun p hp => (g.contDiffAt_om (hg p hp)).2
  have k : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      fderiv ℝ g.om2 p (1, 0) + (-fderiv ℝ g.om1 p) (0, 1) = -(g.K p * √(g.W p)) := by
    intro p hp
    obtain ⟨hE, hF, hG, h0, hW⟩ := hg p hp
    obtain ⟨a, b, ha, hb, hab⟩ := g.d_omega hE hF hG h0 hW
    have e1 := (hasDerivAt_dU ((c2 p hp).differentiableAt (by norm_num))).unique ha
    have e2 := (hasDerivAt_dV ((c1 p hp).differentiableAt (by norm_num))).unique hb
    rw [← hab, ← e1, ← e2]
    simp [dU, dV, sub_eq_add_neg]
  have h := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt g.om2 (fun p => -g.om1 p)
    (fun p => fderiv ℝ g.om2 p) (fun p => -fderiv ℝ g.om1 p) a₁ a₂ b₁ b₂
    (fun p hp => (c2 p hp).continuousAt.continuousWithinAt)
    (fun p hp => (c1 p hp).continuousAt.neg.continuousWithinAt)
    (fun p hp => ((c2 p (hsub hp)).differentiableAt (by norm_num)).hasFDerivAt)
    (fun p hp => ((c1 p (hsub hp)).differentiableAt (by norm_num)).hasFDerivAt.neg)
    (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc) fun p hp => by
      refine ContinuousAt.continuousWithinAt ?_
      have d1 := ((c1 p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
      have d2 := ((c2 p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
      exact (d2.clm_apply continuousAt_const).add (d1.neg.clm_apply continuousAt_const))
  have h' : ∫ u in a₁..b₁, ∫ v in a₂..b₂,
      fderiv ℝ g.om2 (u, v) (1, 0) + (-fderiv ℝ g.om1 (u, v)) (0, 1) =
      -∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v hv => k (u, v) ⟨hu, hv⟩
  rw [h'] at h
  simp only [intervalIntegral.integral_neg] at h
  linarith

/-- Transport along a segment of a line `v = const`. -/
theorem transport_u {a b v : ℝ} {Z : ℝ → ℝ × ℝ} (hg : ∀ t ∈ Set.uIcc a b, g.Regular (t, v))
    (hZ : ∀ t ∈ Set.uIcc a b, g.Parallel (fun s => (s, v)) (fun _ => (1, 0)) Z t) :
    g.frame (b, v) (Z b) =
      Complex.exp (-(Complex.I * (∫ t in a..b, g.om1 (t, v) : ℝ))) * g.frame (a, v) (Z a) := by
  refine turn (w := fun t => g.om1 (t, v)) (ζ := fun t => g.frame (t, v) (Z t)) (fun t ht => ?_)
    fun t ht => ?_
  · have h := ((g.contDiffAt_om (hg t ht)).1.eventually (by simp)).mono fun q hq => hq.continuousAt
    have hc : ContinuousAt (fun s : ℝ => (s, v)) t := by fun_prop
    exact (hc.eventually h).mono fun s hs =>
      ContinuousAt.comp (f := fun s : ℝ => (s, v)) hs (by fun_prop)
  · obtain ⟨hE, hF, hG, h0, hW⟩ := hg t ht
    have h := g.hasDerivAt_frame (c := fun s => (s, v)) (c' := fun _ => (1, 0))
      (hE.differentiableAt (by norm_num))
      (hF.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num)) h0 hW
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t v)) (hZ t ht)
    simpa using h

/-- Transport along a segment of a line `u = const`. -/
theorem transport_v {a b u : ℝ} {Z : ℝ → ℝ × ℝ} (hg : ∀ t ∈ Set.uIcc a b, g.Regular (u, t))
    (hZ : ∀ t ∈ Set.uIcc a b, g.Parallel (fun s => (u, s)) (fun _ => (0, 1)) Z t) :
    g.frame (u, b) (Z b) =
      Complex.exp (-(Complex.I * (∫ t in a..b, g.om2 (u, t) : ℝ))) * g.frame (u, a) (Z a) := by
  refine turn (w := fun t => g.om2 (u, t)) (ζ := fun t => g.frame (u, t) (Z t)) (fun t ht => ?_)
    fun t ht => ?_
  · have h := ((g.contDiffAt_om (hg t ht)).2.eventually (by simp)).mono fun q hq => hq.continuousAt
    have hc : ContinuousAt (fun s : ℝ => (u, s)) t := by fun_prop
    exact (hc.eventually h).mono fun s hs =>
      ContinuousAt.comp (f := fun s : ℝ => (u, s)) hs (by fun_prop)
  · obtain ⟨hE, hF, hG, h0, hW⟩ := hg t ht
    have h := g.hasDerivAt_frame (c := fun s => (u, s)) (c' := fun _ => (0, 1))
      (hE.differentiableAt (by norm_num))
      (hF.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num)) h0 hW
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)) (hZ t ht)
    simpa using h

/-- **Holonomy is the enclosed curvature**, for every metric and every coordinate rectangle. A
vector is carried parallel along the four sides, run anticlockwise (`Z₁` along the bottom, `Z₂` up
the right side, `Z₃` back along the top, `Z₄` down the left side). It comes back turned by the
angle `∬ K dA`, `dA = √(EG - F²) du dv`. -/
theorem holonomy_rectangle {a₁ b₁ a₂ b₂ : ℝ}
    (hg : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, g.Regular p) {Z₁ Z₂ Z₃ Z₄ : ℝ → ℝ × ℝ}
    (h₁ : ∀ t ∈ Set.uIcc a₁ b₁, g.Parallel (fun s => (s, a₂)) (fun _ => (1, 0)) Z₁ t)
    (h₂ : ∀ t ∈ Set.uIcc a₂ b₂, g.Parallel (fun s => (b₁, s)) (fun _ => (0, 1)) Z₂ t)
    (h₃ : ∀ t ∈ Set.uIcc a₁ b₁, g.Parallel (fun s => (s, b₂)) (fun _ => (1, 0)) Z₃ t)
    (h₄ : ∀ t ∈ Set.uIcc a₂ b₂, g.Parallel (fun s => (a₁, s)) (fun _ => (0, 1)) Z₄ t)
    (c₁ : Z₂ a₂ = Z₁ b₁) (c₂ : Z₃ b₁ = Z₂ b₂) (c₃ : Z₄ b₂ = Z₃ a₁) :
    g.frame (a₁, a₂) (Z₄ a₂) =
      Complex.exp (Complex.I * (∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v)) : ℝ)) *
        g.frame (a₁, a₂) (Z₁ a₁) := by
  have l1 : a₁ ∈ Set.uIcc a₁ b₁ := Set.left_mem_uIcc
  have r1 : b₁ ∈ Set.uIcc a₁ b₁ := Set.right_mem_uIcc
  have l2 : a₂ ∈ Set.uIcc a₂ b₂ := Set.left_mem_uIcc
  have r2 : b₂ ∈ Set.uIcc a₂ b₂ := Set.right_mem_uIcc
  have e1 := g.transport_u (fun t ht => hg (t, a₂) ⟨ht, l2⟩) h₁
  have e2 := g.transport_v (fun t ht => hg (b₁, t) ⟨r1, ht⟩) h₂
  have e3 := g.transport_u (a := b₁) (b := a₁) (v := b₂) (Z := Z₃)
    (fun t ht => hg (t, b₂) ⟨Set.uIcc_comm a₁ b₁ ▸ ht, r2⟩)
    (fun t ht => h₃ t (Set.uIcc_comm a₁ b₁ ▸ ht))
  have e4 := g.transport_v (a := b₂) (b := a₂) (u := a₁) (Z := Z₄)
    (fun t ht => hg (a₁, t) ⟨l1, Set.uIcc_comm a₂ b₂ ▸ ht⟩)
    (fun t ht => h₄ t (Set.uIcc_comm a₂ b₂ ▸ ht))
  rw [e4, c₃, e3, c₂, e2, c₁, e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have h := g.circuit_omega hg
  have h' : (∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v))) =
      -((∫ t in a₁..b₁, g.om1 (t, a₂)) + (∫ t in a₂..b₂, g.om2 (b₁, t)) +
        (∫ t in b₁..a₁, g.om1 (t, b₂)) + ∫ t in b₂..a₂, g.om2 (a₁, t)) := by
    rw [intervalIntegral.integral_symm a₁ b₁, intervalIntegral.integral_symm a₂ b₂]
    linarith
  rw [h']
  push_cast
  ring

/-! ## Gauss–Bonnet for a coordinate rectangle -/

/-- The geodesic curvature times the speed, `κ_g ds/dt`, of a path with the velocity `x` and the
covariant acceleration `y`: the area form `dA(x, y)` over `⟨x, x⟩`. -/
noncomputable def bend (p x y : ℝ × ℝ) : ℝ := √(g.W p) * (x.1 * y.2 - x.2 * y.1) / g.dot p x x

/-- The angle from `U` to `V`. -/
noncomputable def angle (p : ℝ × ℝ) : ℝ := π / 2 - arctan (g.F p / √(g.W p))

/-- It lies between `0` and `π`, and its cosine is `⟨U, V⟩ / (|U| |V|)`. -/
theorem angle_spec {p : ℝ × ℝ} (h0 : 0 < g.E p) (hW : 0 < g.W p) :
    0 < g.angle p ∧ g.angle p < π ∧ cos (g.angle p) = g.F p / (√(g.E p) * √(g.G p)) := by
  have h1 := arctan_lt_pi_div_two (g.F p / √(g.W p))
  have h2 := neg_pi_div_two_lt_arctan (g.F p / √(g.W p))
  refine ⟨by unfold angle; linarith, by unfold angle; linarith, ?_⟩
  have hs : 0 < √(g.W p) := sqrt_pos.mpr hW
  have h3 : 1 + (g.F p / √(g.W p)) ^ 2 = g.E p * g.G p / g.W p := by
    rw [div_pow, sq_sqrt hW.le]
    have := hW.ne'
    field_simp
    unfold W
    ring
  rw [angle, cos_pi_div_two_sub, sin_arctan, h3, sqrt_div' _ hW.le, sqrt_mul h0.le]
  field_simp

/-- Along a line `v = const` the geodesic curvature is the turning of the frame. -/
theorem bend_u (p : ℝ × ℝ) : g.bend p (1, 0) (g.nUU p) = g.om1 p := by
  simp [bend, om1, dot]
  ring

/-- Along a line `u = const` the angle from `U` turns by the bending of the line less the turning
of the frame. -/
theorem hasDerivAt_angle {p : ℝ × ℝ} (h : g.Regular p) :
    HasDerivAt (fun t => g.angle (p.1, t)) (g.bend p (0, 1) (g.nVV p) - g.om2 p) p.2 := by
  obtain ⟨hE, hF, hG, h0, hW⟩ := h
  have dE := hasDerivAt_dV (hE.differentiableAt (by norm_num))
  have dF := hasDerivAt_dV (hF.differentiableAt (by norm_num))
  have dG := hasDerivAt_dV (hG.differentiableAt (by norm_num))
  have hs : 0 < √(g.W p) := sqrt_pos.mpr hW
  have hs2 : g.W p = √(g.W p) ^ 2 := (sq_sqrt hW.le).symm
  have hG0 : 0 < g.G p := by
    have : 0 < g.E p * g.G p := by
      have := hW
      unfold W at this
      nlinarith [sq_nonneg (g.F p)]
    exact (mul_pos_iff_of_pos_left h0).mp this
  have hWe : g.E p * g.G p - g.F p ^ 2 = √(g.W p) ^ 2 := hs2
  have dW := ((dE.mul dG).sub (dF.pow 2))
  have h1 := ((dF.div (dW.sqrt hW.ne') hs.ne').arctan).const_sub (π / 2)
  refine h1.congr_deriv ?_
  have hEG : g.F p ^ 2 = g.E p * g.G p - √(g.W p) ^ 2 := by rw [← hWe]; ring
  have hq : 1 + (g.F p / √(g.W p)) ^ 2 = g.E p * g.G p / √(g.W p) ^ 2 := by
    rw [div_pow, eq_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), hEG]; ring
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Prod.mk.eta, bend, om2, nUV,
    nVV,
    raise, dot, hWe, zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero, zero_sub]
  rw [sqrt_sq hs.le, hq]
  generalize √(g.W p) = s at *
  rw [hs2]
  have hE0 := h0.ne'
  have hs0 := hs.ne'
  have hG1 := hG0.ne'
  generalize g.E p = E at *
  generalize g.F p = F at *
  generalize g.G p = G at *
  field_simp
  push_cast
  linear_combination 2 * dV g.F p * hWe

private theorem contDiffAt_bend_v {p : ℝ × ℝ} (h : g.Regular p) :
    ContDiffAt ℝ 1 (fun q => g.bend q (0, 1) (g.nVV q)) p := by
  obtain ⟨hE, hF, hG, h0, hW⟩ := h
  have c1 : (1 : ℕ∞) + 1 ≤ 2 := by norm_num
  have cE : ContDiffAt ℝ 1 g.E p := hE.of_le (by norm_num)
  have cF : ContDiffAt ℝ 1 g.F p := hF.of_le (by norm_num)
  have cG : ContDiffAt ℝ 1 g.G p := hG.of_le (by norm_num)
  have cFv : ContDiffAt ℝ 1 (dV g.F) p := contDiffAt_dV (n := 2) (m := 1) hF c1
  have cGu : ContDiffAt ℝ 1 (dU g.G) p := contDiffAt_dU (n := 2) (m := 1) hG c1
  have cGv : ContDiffAt ℝ 1 (dV g.G) p := contDiffAt_dV (n := 2) (m := 1) hG c1
  have cW : ContDiffAt ℝ 1 g.W p := (cE.mul cG).sub (cF.pow 2)
  have hG0 : g.G p ≠ 0 := by
    intro h
    have := hW
    unfold W at this
    rw [h] at this
    nlinarith [sq_nonneg (g.F p)]
  have cN : ContDiffAt ℝ 1 (fun q => (g.nVV q).1) p :=
    ((cG.mul (cFv.sub (cGu.div_const 2))).sub (cF.mul (cGv.div_const 2))).div cW hW.ne'
  have e : (fun q => g.bend q (0, 1) (g.nVV q)) = fun q => -(√(g.W q) * (g.nVV q).1) / g.G q := by
    ext q; simp [bend, dot]
  rw [e]
  exact ((cW.sqrt hW.ne').mul cN).neg.div cG hG0

/-- **The theorem of Gauss and Bonnet for a coordinate rectangle**, for every metric: the
curvature inside, the geodesic curvature of the four sides (run anticlockwise) and the four
exterior angles add up to `2π`. The angles inside are `β` at two opposite corners and `π - β` at
the other two, `β` the angle from `U` to `V`. -/
theorem gauss_bonnet_rectangle {a₁ b₁ a₂ b₂ : ℝ}
    (hg : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, g.Regular p) :
    (∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v))) +
      ((∫ u in a₁..b₁, g.bend (u, a₂) (1, 0) (g.nUU (u, a₂))) +
        (∫ v in a₂..b₂, g.bend (b₁, v) (0, 1) (g.nVV (b₁, v))) -
        (∫ u in a₁..b₁, g.bend (u, b₂) (1, 0) (g.nUU (u, b₂))) -
        ∫ v in a₂..b₂, g.bend (a₁, v) (0, 1) (g.nVV (a₁, v))) +
      ((π - g.angle (a₁, a₂)) + (π - (π - g.angle (b₁, a₂))) + (π - g.angle (b₁, b₂)) +
        (π - (π - g.angle (a₁, b₂)))) = 2 * π := by
  have side : ∀ u ∈ Set.uIcc a₁ b₁, ∫ v in a₂..b₂, g.bend (u, v) (0, 1) (g.nVV (u, v)) =
      (∫ v in a₂..b₂, g.om2 (u, v)) + (g.angle (u, b₂) - g.angle (u, a₂)) := by
    intro u hu
    have hc : ∀ v : ℝ, ContinuousAt (fun s : ℝ => (u, s)) v := fun v => by fun_prop
    have i1 : IntervalIntegrable (fun v => g.bend (u, v) (0, 1) (g.nVV (u, v)))
        MeasureTheory.volume a₂ b₂ := by
      refine ContinuousOn.intervalIntegrable fun v hv => ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (f := fun s : ℝ => (u, s))
        (g.contDiffAt_bend_v (hg (u, v) ⟨hu, hv⟩)).continuousAt (hc v)
    have i2 : IntervalIntegrable (fun v => g.om2 (u, v)) MeasureTheory.volume a₂ b₂ := by
      refine ContinuousOn.intervalIntegrable fun v hv => ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (f := fun s : ℝ => (u, s))
        (g.contDiffAt_om (hg (u, v) ⟨hu, hv⟩)).2.continuousAt (hc v)
    have hd : ∀ v ∈ Set.uIcc a₂ b₂, HasDerivAt (fun t => g.angle (u, t))
        (g.bend (u, v) (0, 1) (g.nVV (u, v)) - g.om2 (u, v)) v := fun v hv =>
      g.hasDerivAt_angle (p := (u, v)) (hg (u, v) ⟨hu, hv⟩)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
    rw [intervalIntegral.integral_sub i1 i2] at h
    linarith
  have h := g.circuit_omega hg
  simp only [bend_u]
  rw [side b₁ Set.right_mem_uIcc, side a₁ Set.left_mem_uIcc]
  linarith

/-! ## The curvature depends on the metric alone; three families of metrics -/

/-- Two metrics that agree near `p` have the same curvature at `p`. -/
theorem K_congr {g k : SurfaceMetric} {p : ℝ × ℝ} (hE : g.E =ᶠ[𝓝 p] k.E) (hF : g.F =ᶠ[𝓝 p] k.F)
    (hG : g.G =ᶠ[𝓝 p] k.G) : g.K p = k.K p := by
  have h : ∀ᶠ q in 𝓝 p, g.nVV q = k.nVV q ∧ g.nUV q = k.nUV q ∧ g.nUU q = k.nUU q := by
    filter_upwards [hE.eventuallyEq_nhds, hF.eventuallyEq_nhds, hG.eventuallyEq_nhds]
      with q h1 h2 h3
    have e1 := h1.eq_of_nhds
    have e2 := h2.eq_of_nhds
    have e3 := h3.eq_of_nhds
    simp only [nVV, nUV, nUU, raise, W, e1, e2, e3, dU_congr h1, dV_congr h1, dU_congr h2,
      dV_congr h2,
      dU_congr h3, dV_congr h3, and_self]
  obtain ⟨h1, h2, h3⟩ := h.self_of_nhds
  have d1 := dU_congr (h.mono fun q hq => hq.1)
  have d2 := dV_congr (h.mono fun q hq => hq.2.1)
  simp only [K, funext g.nablaV_V, funext g.nablaU_V, funext k.nablaV_V, funext k.nablaU_V, nablaU,
    nablaV, dot, W, h1, h2, h3, d1, d2, hE.eq_of_nhds, hF.eq_of_nhds, hG.eq_of_nhds]

/-- **Bending does not change the curvature** (§4.F; Pinkall & Gross, Theorem 9.9): two patches in
space with the same metric have the same `(LN - M²)/(EG - F²)`. -/
theorem egregium_isometric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f k : ℝ × ℝ → H} {p : ℝ × ℝ} (hH : Module.finrank ℝ H = 3) (hf : ContDiffAt ℝ 3 f p)
    (hk : ContDiffAt ℝ 3 k p) (hW : (ofPatch f).W p ≠ 0) (hE : (ofPatch f).E =ᶠ[𝓝 p] (ofPatch k).E)
    (hF : (ofPatch f).F =ᶠ[𝓝 p] (ofPatch k).F) (hG : (ofPatch f).G =ᶠ[𝓝 p] (ofPatch k).G) {n m : H}
    (hn : ‖n‖ = 1) (hu : ⟪n, dU f p⟫_ℝ = 0) (hv : ⟪n, dV f p⟫_ℝ = 0) (hm : ‖m‖ = 1)
    (hu' : ⟪m, dU k p⟫_ℝ = 0) (hv' : ⟪m, dV k p⟫_ℝ = 0) :
    (⟪dU (dU f) p, n⟫_ℝ * ⟪dV (dV f) p, n⟫_ℝ - ⟪dU (dV f) p, n⟫_ℝ ^ 2) / (ofPatch f).W p =
      (⟪dU (dU k) p, m⟫_ℝ * ⟪dV (dV k) p, m⟫_ℝ - ⟪dU (dV k) p, m⟫_ℝ ^ 2) / (ofPatch k).W p := by
  have hW' : (ofPatch k).W p ≠ 0 := by
    have : (ofPatch k).W p = (ofPatch f).W p := by
      simp only [W, hE.eq_of_nhds, hF.eq_of_nhds, hG.eq_of_nhds]
    rwa [this]
  rw [egregium hH hf hW hn hu hv, egregium hH hk hW' hm hu' hv', K_congr hE hF hG]

/-- **Jacobi's metric** `(E - V)(du² + dv²)` of a motion with the energy `E` in the potential `V`.
-/
theorem K_jacobi {V : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (E : ℝ) (hV : ContDiffAt ℝ 2 V p) (h : E - V p ≠ 0) :
    (conformal fun q => E - V q).K p =
      ((E - V p) * (dU (dU V) p + dV (dV V) p) + (dU V p ^ 2 + dV V p ^ 2)) /
        (2 * (E - V p) ^ 3) := by
  have hu : ∀ q, dU (fun q => E - V q) q = -dU V q := fun q => by simp [dU, fderiv_const_sub]
  have hv : ∀ q, dV (fun q => E - V q) q = -dV V q := fun q => by simp [dV, fderiv_const_sub]
  have huu : dU (dU fun q => E - V q) p = -dU (dU V) p := by
    rw [funext hu, dU, fderiv_fun_neg]; rfl
  have hvv : dV (dV fun q => E - V q) p = -dV (dV V) p := by
    rw [funext hv, dV, fderiv_fun_neg]; rfl
  rw [K_conformal (contDiffAt_const.sub hV) h, hu, hv, huu, hvv]
  field_simp
  ring

/-- **Geodesic polar coordinates**: the metric `dr² + f² dθ²` has the curvature `-f_rr / f`, which
is Jacobi's equation `f_rr = -K f`. -/
theorem K_polar {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) (h0 : f p ≠ 0) :
    (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => f q ^ 2).K p = -(dU (dU f) p / f p) := by
  set g : SurfaceMetric := SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => f q ^ 2 with hg
  have hWp : g.W p = f p ^ 2 := by simp [W, hg]
  have hW : g.W p ≠ 0 := by rw [hWp]; positivity
  have h := g.gauss_formula (p := p) contDiffAt_const contDiffAt_const (hf.pow 2) hW
  have hd := hf.differentiableAt (by norm_num)
  have hu := (contDiffAt_dU (n := 2) (m := 1) hf (by norm_num)).differentiableAt (by norm_num)
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have z1 : ∀ (c : ℝ) q, dU (fun _ : ℝ × ℝ => c) q = 0 := fun c q => by simp [dU]
  have z2 : ∀ (c : ℝ) q, dV (fun _ : ℝ × ℝ => c) q = 0 := fun c q => by simp [dV]
  have a1 : ∀ᶠ q in 𝓝 p, dU g.G q = 2 * f q * dU f q :=
    (eventually_differentiableAt hf).mono fun q hq => dU_comp (hsq _) hq
  have e1 : dU (fun q => dV g.F q - dU g.G q / 2) p = -(dU f p * dU f p + f p * dU (dU f) p) := by
    rw [dU_congr (g := fun q => (-f q) * dU f q)
      (a1.mono fun q hq => by simp only [hg, z2] at hq ⊢; rw [hq]; ring),
      dU_mul (by fun_prop) hu]
    have : dU (fun q => -f q) p = -dU f p := by rw [dU, fderiv_fun_neg]; rfl
    rw [this]
    ring
  have e2 : dV (fun q => dV g.E q / 2) p = 0 := by
    have : (fun q => dV g.E q / 2) = fun _ => (0 : ℝ) := by ext q; simp [hg, z2]
    rw [this, z2]
  have hN : dU g.G p = 2 * f p * dU f p := a1.self_of_nhds
  have hK : g.K p = g.K p * g.W p / g.W p := by field_simp
  rw [hK, h, e1, e2]
  simp only [nUU, nUV, nVV, hN, hWp, raise, dot]
  simp only [hg, z1, z2]
  field_simp
  ring

/-! ## The examples of the lesson -/

/-- The partial derivatives of a function of `v` alone. -/
theorem dV_of_snd {h : ℝ → ℝ} {h' : ℝ} {p : ℝ × ℝ} (hh : HasDerivAt h h' p.2) :
    dV (fun q : ℝ × ℝ => h q.2) p = h' ∧ dU (fun q : ℝ × ℝ => h q.2) p = 0 := by
  have := (hh.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).fderiv
  constructor
  · rw [dV, show (fun q : ℝ × ℝ => h q.2) = h ∘ Prod.snd from rfl, this]; simp
  · rw [dU, show (fun q : ℝ × ℝ => h q.2) = h ∘ Prod.snd from rfl, this]; simp

/-- A conformal factor that depends on `v` alone: `K = -(l l'' - l'²) / l⁴`. -/
theorem K_conformal_v {l l' : ℝ → ℝ} {l'' : ℝ} {p : ℝ × ℝ} (h0 : 0 < l p.2)
    (hl : ContDiffAt ℝ 2 l p.2)
    (h1 : ∀ᶠ v in 𝓝 p.2, HasDerivAt l (l' v) v) (h2 : HasDerivAt l' l'' p.2) :
    (conformal fun q => l q.2 ^ 2).K p = -(l p.2 * l'' - l' p.2 ^ 2) / l p.2 ^ 4 := by
  have c : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => l q.2) p := hl.comp p contDiffAt_snd
  have hc : ContinuousAt (fun q : ℝ × ℝ => q.2) p := continuousAt_snd
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 p, HasDerivAt (fun v => log (l v)) (l' q.2 / l q.2) q.2 := by
    have h3 := hl.continuousAt.eventually_ne h0.ne'
    filter_upwards [hc.eventually h1, hc.eventually h3] with q a b
    exact a.log b
  have a1 : dV (dV fun q : ℝ × ℝ => log (l q.2)) p =
      (l'' * l p.2 - l' p.2 * l' p.2) / l p.2 ^ 2 := by
    rw [dV_congr (g := fun q : ℝ × ℝ => l' q.2 / l q.2) (near.mono fun q hq =>
      (dV_of_snd (h := fun v => log (l v)) hq).1)]
    exact (dV_of_snd (h := fun v => l' v / l v) (h2.div h1.self_of_nhds h0.ne')).1
  have a2 : dU (dU fun q : ℝ × ℝ => log (l q.2)) p = 0 := by
    rw [dU_congr (g := fun _ : ℝ × ℝ => (0 : ℝ)) (near.mono fun q hq =>
      (dV_of_snd (h := fun v => log (l v)) hq).2)]
    simp [dU]
  rw [K_conformal_log c h0, a1, a2]
  field_simp
  ring

/-- **The hyperbolic plane**, `λ = 1 / v` on the half-plane `v > 0`: `K = -1`, without any surface
in space. -/
theorem K_half_plane {p : ℝ × ℝ} (hv : 0 < p.2) :
    (conformal fun q => (q.2⁻¹) ^ 2).K p = -1 := by
  have h1 : ∀ᶠ v in 𝓝 p.2, HasDerivAt (fun v : ℝ => v⁻¹) (-(v ^ 2)⁻¹) v :=
    (eventually_ne_nhds hv.ne').mono fun v h => hasDerivAt_inv h
  have h2 : HasDerivAt (fun v : ℝ => -(v ^ 2)⁻¹) (2 * p.2 / (p.2 ^ 2) ^ 2) p.2 := by
    refine ((hasDerivAt_pow 2 p.2).inv (by positivity)).neg.congr_deriv ?_
    simp; ring
  rw [K_conformal_v (l := fun v => v⁻¹) (inv_pos.mpr hv) (contDiffAt_inv ℝ hv.ne') h1 h2]
  have := hv.ne'
  field_simp
  ring

/-- A partial derivative is the derivative along the line. -/
private theorem dU_eq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) {a : ℝ}
    (h : HasDerivAt (fun t => f (t, q.2)) a q.1) : dU f q = a := by
  have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.1 h1).unique h

private theorem dV_eq {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) {a : ℝ}
    (h : HasDerivAt (fun t => f (q.1, t)) a q.2) : dV f q = a := by
  have h1 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.2 h1).unique h

/-- **Riemann's formula** (1854): the metric `(2 |dz| / (1 + κ |z|²))²` has the constant curvature
`κ`. For `κ = 1` it is the sphere on its stereographic map, for `κ = -1` Poincaré's disc. -/
theorem K_stereographic (κ : ℝ) {p : ℝ × ℝ} (h : 1 + κ * (p.1 ^ 2 + p.2 ^ 2) ≠ 0) :
    (conformal fun q => (2 / (1 + κ * (q.1 ^ 2 + q.2 ^ 2))) ^ 2).K p = κ := by
  set D : ℝ × ℝ → ℝ := fun q => 1 + κ * (q.1 ^ 2 + q.2 ^ 2) with hD
  have hDc : ContDiff ℝ 2 D := by fun_prop
  have hL : ∀ q, D q ≠ 0 → ContDiffAt ℝ 2 (fun q => (2 / D q) ^ 2) q := fun q hq =>
    (contDiffAt_const.div hDc.contDiffAt hq).pow 2
  have hev : ∀ᶠ q in 𝓝 p, D q ≠ 0 := hDc.continuous.continuousAt.eventually_ne h
  -- the derivatives of `D` along the two lines
  have hDu : ∀ q : ℝ × ℝ, HasDerivAt (fun t => D (t, q.2)) (2 * κ * q.1) q.1 := fun q =>
    ((((hasDerivAt_pow 2 q.1).add_const (q.2 ^ 2)).const_mul κ).const_add 1).congr_deriv
      (by push_cast; ring)
  have hDv : ∀ q : ℝ × ℝ, HasDerivAt (fun t => D (q.1, t)) (2 * κ * q.2) q.2 := fun q =>
    ((((hasDerivAt_pow 2 q.2).const_add (q.1 ^ 2)).const_mul κ).const_add 1).congr_deriv
      (by push_cast; ring)
  -- first derivatives of the factor
  have h1u : ∀ q, D q ≠ 0 → dU (fun q => (2 / D q) ^ 2) q = -16 * κ * q.1 / D q ^ 3 :=
    fun q hq => by
    refine dU_eq ((hL q hq).differentiableAt (by norm_num)) ?_
    refine (((hasDerivAt_const q.1 (2 : ℝ)).fun_div (hDu q) hq).fun_pow 2).congr_deriv ?_
    simp only [Prod.mk.eta, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have h1v : ∀ q, D q ≠ 0 → dV (fun q => (2 / D q) ^ 2) q = -16 * κ * q.2 / D q ^ 3 :=
    fun q hq => by
    refine dV_eq ((hL q hq).differentiableAt (by norm_num)) ?_
    refine (((hasDerivAt_const q.2 (2 : ℝ)).fun_div (hDv q) hq).fun_pow 2).congr_deriv ?_
    simp only [Prod.mk.eta, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  -- second derivatives at `p`
  have h2u : dU (dU fun q => (2 / D q) ^ 2) p
      = -16 * κ / D p ^ 3 + 96 * κ ^ 2 * p.1 ^ 2 / D p ^ 4 := by
    have he : dU (fun q => (2 / D q) ^ 2) =ᶠ[𝓝 p] fun q => -16 * κ * q.1 / D q ^ 3 :=
      hev.mono fun q hq => h1u q hq
    rw [show dU (dU fun q => (2 / D q) ^ 2) p = dU (fun q => -16 * κ * q.1 / D q ^ 3) p by
      rw [dU, he.fderiv_eq]; rfl]
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => -16 * κ * q.1 / D q ^ 3) p :=
      ((by fun_prop : ContDiff ℝ 1 fun q : ℝ × ℝ => -16 * κ * q.1).contDiffAt.div
        ((hDc.of_le (by norm_num) : ContDiff ℝ 1 D).contDiffAt.pow 3)
        (pow_ne_zero 3 h)).differentiableAt (by norm_num)
    refine dU_eq hd ?_
    refine (((hasDerivAt_id' p.1).const_mul (-16 * κ)).fun_div ((hDu p).fun_pow 3)
      (pow_ne_zero 3 h)).congr_deriv ?_
    simp only [Prod.mk.eta, Nat.cast_ofNat, Nat.add_one_sub_one]
    have h' : D p ≠ 0 := h
    field_simp
    ring
  have h2v : dV (dV fun q => (2 / D q) ^ 2) p
      = -16 * κ / D p ^ 3 + 96 * κ ^ 2 * p.2 ^ 2 / D p ^ 4 := by
    have he : dV (fun q => (2 / D q) ^ 2) =ᶠ[𝓝 p] fun q => -16 * κ * q.2 / D q ^ 3 :=
      hev.mono fun q hq => h1v q hq
    rw [show dV (dV fun q => (2 / D q) ^ 2) p = dV (fun q => -16 * κ * q.2 / D q ^ 3) p by
      rw [dV, he.fderiv_eq]; rfl]
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => -16 * κ * q.2 / D q ^ 3) p :=
      ((by fun_prop : ContDiff ℝ 1 fun q : ℝ × ℝ => -16 * κ * q.2).contDiffAt.div
        ((hDc.of_le (by norm_num) : ContDiff ℝ 1 D).contDiffAt.pow 3)
        (pow_ne_zero 3 h)).differentiableAt (by norm_num)
    refine dV_eq hd ?_
    refine (((hasDerivAt_id' p.2).const_mul (-16 * κ)).fun_div ((hDv p).fun_pow 3)
      (pow_ne_zero 3 h)).congr_deriv ?_
    simp only [Prod.mk.eta, Nat.cast_ofNat, Nat.add_one_sub_one]
    have h' : D p ≠ 0 := h
    field_simp
    ring
  have h' : D p ≠ 0 := h
  rw [K_conformal (hL p h) (pow_ne_zero 2 (div_ne_zero two_ne_zero h)), h2u, h2v, h1u p h, h1v p h]
  have hp : κ * (p.1 ^ 2 + p.2 ^ 2) = D p - 1 := by simp [hD]
  field_simp
  linear_combination (-64 * κ) * hp

/-- **Poincaré's disc**, `ds = 2 |dz| / (1 - |z|²)`: the curvature is `-1`. -/
theorem K_disc {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 < 1) :
    (conformal fun q => (2 / (1 - (q.1 ^ 2 + q.2 ^ 2))) ^ 2).K p = -1 := by
  rw [show (fun q : ℝ × ℝ => (2 / (1 - (q.1 ^ 2 + q.2 ^ 2))) ^ 2)
      = fun q => (2 / (1 + -1 * (q.1 ^ 2 + q.2 ^ 2))) ^ 2 by
    funext q
    rw [neg_one_mul, ← sub_eq_add_neg]]
  exact K_stereographic (-1) (by linarith)

/-- **The catenoid and the helicoid**, `λ = cosh v`: both have `K = -1 / cosh⁴ v`. -/
theorem K_catenoid (p : ℝ × ℝ) :
    (conformal fun q => cosh q.2 ^ 2).K p = -(1 / cosh p.2 ^ 4) := by
  rw [K_conformal_v (l := cosh) (cosh_pos _) contDiff_cosh.contDiffAt
    (Eventually.of_forall fun v => hasDerivAt_cosh v) (hasDerivAt_sinh p.2)]
  have h := cosh_sq p.2
  rw [neg_div]
  congr 2
  linarith [sq (cosh p.2)]

/-- The partial derivative of a function of `u` alone. -/
theorem dU_of_fst {h : ℝ → ℝ} {h' : ℝ} {p : ℝ × ℝ} (hh : HasDerivAt h h' p.1) :
    dU (fun q : ℝ × ℝ => h q.1) p = h' := by
  have := (hh.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).fderiv
  rw [dU, show (fun q : ℝ × ℝ => h q.1) = h ∘ Prod.fst from rfl, this]; simp

/-- **A surface of revolution**, `dr² + f(r)² dθ²`, where `r` is the length along a meridian:
`K = -f'' / f`. -/
theorem K_revolution {f f' : ℝ → ℝ} {f'' : ℝ} {p : ℝ × ℝ} (h0 : f p.1 ≠ 0)
    (hf : ContDiffAt ℝ 2 f p.1) (h1 : ∀ᶠ r in 𝓝 p.1, HasDerivAt f (f' r) r)
    (h2 : HasDerivAt f' f'' p.1) :
    (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => f q.1 ^ 2).K p = -(f'' / f p.1) := by
  have c : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1) p := hf.comp p contDiffAt_fst
  have hc : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuousAt_fst
  have a : dU (dU fun q : ℝ × ℝ => f q.1) p = f'' := by
    rw [dU_congr (g := fun q : ℝ × ℝ => f' q.1)
      ((hc.eventually h1).mono fun q hq => dU_of_fst hq)]
    exact dU_of_fst h2
  rw [K_polar c h0, a]

/-- **The sphere of the radius `R`** in the distance `r` from a pole and the longitude:
`f = R sin (r / R)` and `K = 1 / R²`. -/
theorem K_sphere {R : ℝ} (hR : R ≠ 0) {p : ℝ × ℝ} (h : sin (p.1 / R) ≠ 0) :
    (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => (R * sin (q.1 / R)) ^ 2).K p =
      1 / R ^ 2 := by
  have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => R * sin (r / R)) (cos (r / R)) r := fun r => by
    refine ((((hasDerivAt_id r).div_const R).sin).const_mul R).congr_deriv ?_
    simp; field_simp
  have h2 : HasDerivAt (fun r : ℝ => cos (r / R)) (-(sin (p.1 / R) / R)) p.1 := by
    refine (((hasDerivAt_id p.1).div_const R).cos).congr_deriv ?_
    simp; field_simp
  rw [K_revolution (f := fun r => R * sin (r / R)) (mul_ne_zero hR h) (by fun_prop)
    (Eventually.of_forall h1) h2]
  field_simp

/-- **The three models** in geodesic polar coordinates (lesson `ehg_exponential_map_curvatures`,
§2): the metrics `dr² + sin² r dθ²`, `dr² + r² dθ²` and `dr² + sinh² r dθ²` have the curvatures
`1`, `0` and `-1`. -/
theorem K_models (p : ℝ × ℝ) :
    (sin p.1 ≠ 0 →
      (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => sin q.1 ^ 2).K p = 1) ∧
    (p.1 ≠ 0 → (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => q.1 ^ 2).K p = 0) ∧
    (p.1 ≠ 0 → (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => sinh q.1 ^ 2).K p = -1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [K_revolution (f := sin) h contDiff_sin.contDiffAt
      (Eventually.of_forall fun r => hasDerivAt_sin r) (hasDerivAt_cos p.1)]
    field_simp
  · rw [K_revolution (f := fun r => r) h contDiffAt_id
      (Eventually.of_forall fun r => hasDerivAt_id r) (hasDerivAt_const p.1 (1 : ℝ))]
    simp
  · have h0 : sinh p.1 ≠ 0 := by rwa [Ne, sinh_eq_zero]
    rw [K_revolution (f := sinh) h0 contDiff_sinh.contDiffAt
      (Eventually.of_forall fun r => hasDerivAt_sinh r) (hasDerivAt_cosh p.1)]
    field_simp

end SurfaceMetric
