import Mathlib
import SpaceLean.Riemann

/-!
# Three metrics of physics computed from their definition

The curvature of `Riemann.lean` is applied to diagonal metrics of spacetime. A point has the
coordinates `x b i p` in a basis `b` of a space of dimension four, and Lean computes every
Christoffel symbol and every component of the curvature from the metric, with no formula taken on
trust.

* **Diagonal metrics**, in any dimension: the Christoffel symbols of `∑ hᵢ dxᵢ²` (`Γ_diag`).
* **Static and spherically symmetric**: `-A dt² + B dr² + r² (dθ² + sin² θ dφ²)` with any two
  functions `A` and `B` of the radius, twice continuously differentiable and without zeros. The
  symbols (`static_Γ`), the Ricci tensor (`static_Ric`) and the curvatures of the six coordinate
  planes (`static_sec`).
* **Schwarzschild's theorem** (`schwarzschild`): the solutions of Einstein's equation in the
  vacuum, `Ric = Λ g`, among these metrics are exactly `1/B = 1 - r_s/r - Λ r²/3`, `A = c/B`. For
  `Λ = 0` this is the black hole of Schwarzschild, for `r_s = 0` the space of de Sitter. The tides
  are `kottler_sec`.
* **The flat expanding universe** `-c² dt² + a(t)² (dx² + dy² + dz²)`: the symbols
  (`expanding_Γ`) and the Ricci tensor (`expanding_Ric`).

The angle `θ` is kept away from the axis by `sin θ ≠ 0`, where the coordinates of the sphere fail.
Birkhoff's theorem, which removes the word static, and the metric of Kerr are not proved here.
-/

open Set Filter Topology Real

set_option maxSynthPendingDepth 3

namespace Vacuum

section Diagonal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis ι ℝ E)

/-- The coordinate `xᵢ` of a point, or of a vector, in the basis `b`. -/
noncomputable def x (i : ι) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)

omit [Fintype ι] in
theorem x_basis (i j : ι) : x b i (b j) = if j = i then 1 else 0 := by
  simp [x, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem ext_x {p q : E} (h : ∀ i, x b i p = x b i q) : p = q :=
  b.ext_elem fun i => by simpa [x] using h i

/-- The diagonal metric `∑ hᵢ dxᵢ²`. -/
noncomputable def diag (h : ι → E → ℝ) (p : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, h i p • (x b i).smulRight (x b i)

omit [DecidableEq ι] in
theorem diag_apply (h : ι → E → ℝ) (p X Y : E) :
    diag b h p X Y = ∑ i, h i p * (x b i X * x b i Y) := by
  simp [diag, sum_apply, smul_apply]

theorem diag_basis (h : ι → E → ℝ) (p X : E) (k : ι) :
    diag b h p X (b k) = h k p * x b k X := by
  rw [diag_apply, Finset.sum_eq_single k (fun j _ hj => by simp [x_basis, hj.symm]) (by simp)]
  simp [x_basis]

theorem isMetric_diag {h : ι → E → ℝ} {U : Set E} (hU : IsOpen U)
    (h0 : ∀ p ∈ U, ∀ i, h i p ≠ 0) (hs : ∀ i, ContDiffOn ℝ 2 (h i) U) :
    Riemann.IsMetric (diag b h) U where
  isOpen := hU
  symm p _ X Y := by
    simp only [diag_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  nondeg p hp X hX := ext_x b fun i => by
    have := hX (b i)
    rw [diag_basis] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_left (h0 p hp i)
  smooth := ContDiffOn.sum fun i _ => (hs i).smul contDiffOn_const

omit [DecidableEq ι] in
theorem fderiv_diag {h : ι → E → ℝ} {p : E} (hs : ∀ i, DifferentiableAt ℝ (h i) p)
    (X Y Z : E) : fderiv ℝ (diag b h) p X Y Z =
      ∑ i, fderiv ℝ (h i) p X * (x b i Y * x b i Z) := by
  have hd : HasFDerivAt (diag b h)
      (∑ i, (fderiv ℝ (h i) p).smulRight ((x b i).smulRight (x b i))) p :=
    HasFDerivAt.fun_sum fun i _ => (hs i).hasFDerivAt.smul_const _
  rw [hd.fderiv]
  simp [sum_apply, smul_apply]

/-- **The Christoffel symbols of a diagonal metric.** -/
theorem Γ_diag {h : ι → E → ℝ} {U : Set E} (hU : IsOpen U) (h0 : ∀ p ∈ U, ∀ i, h i p ≠ 0)
    (hs : ∀ i, ContDiffOn ℝ 2 (h i) U) {p : E} (hp : p ∈ U) (X Y : E) (k : ι) :
    x b k (Riemann.Γ (diag b h) p X Y) =
      (fderiv ℝ (h k) p X * x b k Y + fderiv ℝ (h k) p Y * x b k X -
        ∑ i, fderiv ℝ (h i) p (b k) * (x b i X * x b i Y)) / (2 * h k p) := by
  have hg := isMetric_diag b hU h0 hs
  have hd : ∀ i, DifferentiableAt ℝ (h i) p := fun i =>
    ((hs i).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have H := Riemann.koszul_formula hg hp X Y (b k)
  have e : ∀ V W : E, fderiv ℝ (diag b h) p V W (b k) = fderiv ℝ (h k) p V * x b k W := by
    intro V W
    rw [fderiv_diag b hd, Finset.sum_eq_single k (fun j _ hj => by simp [x_basis, hj.symm])
      (by simp)]
    simp [x_basis]
  rw [e, e, fderiv_diag b hd, diag_basis] at H
  rw [eq_div_iff (mul_ne_zero two_ne_zero (h0 p hp k)), ← H]
  ring

end Diagonal

section Static
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis (Fin 4) ℝ E) {A B : ℝ → ℝ} {V : Set ℝ}

/-- The coefficients `-A(r)`, `B(r)`, `r²`, `r² sin² θ`; the coordinates are `(t, r, θ, φ)`. -/
noncomputable def coeff (A B : ℝ → ℝ) (i : Fin 4) (p : E) : ℝ :=
  ![-A (x b 1 p), B (x b 1 p), x b 1 p ^ 2, (x b 1 p * sin (x b 2 p)) ^ 2] i

/-- The static, spherically symmetric metric `-A dt² + B dr² + r² (dθ² + sin² θ dφ²)`. -/
noncomputable def static (A B : ℝ → ℝ) : E → E →L[ℝ] E →L[ℝ] ℝ := diag b (coeff b A B)

/-- The points with `r ∈ V` that are not on the axis of the sphere. -/
def region (V : Set ℝ) : Set E := {p | x b 1 p ∈ V ∧ sin (x b 2 p) ≠ 0}

theorem region_open (hV : IsOpen V) : IsOpen (region b V) :=
  (hV.preimage (x b 1).continuous).inter
    (isOpen_ne_fun (continuous_sin.comp (x b 2).continuous) continuous_const)

theorem coeff_ne (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0) {p : E} (hp : p ∈ region b V)
    (i : Fin 4) : coeff b A B i p ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h0 _ hp.1
  fin_cases i <;> simp [coeff, h1, h2, h3, hp.2]

theorem coeff_smooth (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) (i : Fin 4) :
    ContDiffOn ℝ 2 (coeff b A B i) (region b V) := by
  have h1 : ContDiffOn ℝ 2 (fun p => x b 1 p) (region b V) := (x b 1).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ 2 (fun p => x b 2 p) (region b V) := (x b 2).contDiff.contDiffOn
  have hm : MapsTo (fun p => x b 1 p) (region b V) V := fun p hp => hp.1
  fin_cases i
  · exact (hA.comp h1 hm).neg
  · exact hB.comp h1 hm
  · exact h1.pow 2
  · exact (h1.mul (contDiff_sin.comp_contDiffOn h2)).pow 2

theorem static_isMetric (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) :
    Riemann.IsMetric (static b A B) (region b V) :=
  isMetric_diag b (region_open b hV) (fun _ hp => coeff_ne b h0 hp) (coeff_smooth b hA hB)

/-- The derivatives of the coefficients in the direction `X`. -/
noncomputable def dCoeff (A B : ℝ → ℝ) (i : Fin 4) (p X : E) : ℝ :=
  ![-(deriv A (x b 1 p) * x b 1 X), deriv B (x b 1 p) * x b 1 X, 2 * x b 1 p * x b 1 X,
    2 * (x b 1 p * sin (x b 2 p)) *
      (x b 1 X * sin (x b 2 p) + x b 1 p * (cos (x b 2 p) * x b 2 X))] i

theorem fderiv_coeff (hV : IsOpen V) (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {p : E}
    (hp : p ∈ region b V) (i : Fin 4) (X : E) :
    fderiv ℝ (coeff b A B i) p X = dCoeff b A B i p X := by
  have h1 : HasFDerivAt (fun p => x b 1 p) (x b 1) p := (x b 1).hasFDerivAt
  have h2 : HasFDerivAt (fun p => x b 2 p) (x b 2) p := (x b 2).hasFDerivAt
  have hA' : HasDerivAt A (deriv A (x b 1 p)) (x b 1 p) :=
    ((hA.contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by norm_num)).hasDerivAt
  have hB' : HasDerivAt B (deriv B (x b 1 p)) (x b 1 p) :=
    ((hB.contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by norm_num)).hasDerivAt
  fin_cases i
  · have h : HasFDerivAt (coeff b A B 0) (-(deriv A (x b 1 p) • x b 1)) p :=
      (hA'.comp_hasFDerivAt p h1).neg
    change fderiv ℝ (coeff b A B 0) p X = _
    rw [h.fderiv]; simp [dCoeff]
  · have h : HasFDerivAt (coeff b A B 1) (deriv B (x b 1 p) • x b 1) p :=
      hB'.comp_hasFDerivAt p h1
    change fderiv ℝ (coeff b A B 1) p X = _
    rw [h.fderiv]; simp [dCoeff]
  · have h : HasFDerivAt (coeff b A B 2) _ p := h1.pow 2
    change fderiv ℝ (coeff b A B 2) p X = _
    rw [h.fderiv]; simp [dCoeff]
  · have h : HasFDerivAt (coeff b A B 3) _ p :=
      (h1.mul ((hasDerivAt_sin (x b 2 p)).comp_hasFDerivAt p h2)).pow 2
    change fderiv ℝ (coeff b A B 3) p X = _
    rw [h.fderiv]; simp [dCoeff]; ring

/-- The Christoffel symbols of the metric, as a vector of components. -/
noncomputable def conn (A B : ℝ → ℝ) (p X Y : E) (k : Fin 4) : ℝ :=
  ![deriv A (x b 1 p) / (2 * A (x b 1 p)) * (x b 1 X * x b 0 Y + x b 0 X * x b 1 Y),
    deriv A (x b 1 p) / (2 * B (x b 1 p)) * (x b 0 X * x b 0 Y) +
      deriv B (x b 1 p) / (2 * B (x b 1 p)) * (x b 1 X * x b 1 Y) -
      x b 1 p / B (x b 1 p) * (x b 2 X * x b 2 Y + sin (x b 2 p) ^ 2 * (x b 3 X * x b 3 Y)),
    (x b 1 X * x b 2 Y + x b 2 X * x b 1 Y) / x b 1 p -
      sin (x b 2 p) * cos (x b 2 p) * (x b 3 X * x b 3 Y),
    (x b 1 X * x b 3 Y + x b 3 X * x b 1 Y) / x b 1 p +
      cos (x b 2 p) / sin (x b 2 p) * (x b 2 X * x b 3 Y + x b 3 X * x b 2 Y)] k

theorem static_Γ (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {p : E} (hp : p ∈ region b V) (X Y : E)
    (k : Fin 4) : x b k (Riemann.Γ (static b A B) p X Y) = conn b A B p X Y k := by
  obtain ⟨h1, h2, h3⟩ := h0 _ hp.1
  have hs := hp.2
  rw [static, Γ_diag b (region_open b hV) (fun _ hp => coeff_ne b h0 hp) (coeff_smooth b hA hB) hp]
  simp only [fderiv_coeff b hV hA hB hp, Fin.sum_univ_four]
  fin_cases k <;> simp [coeff, dCoeff, conn, x_basis] <;> field_simp <;> ring

/-- The components of `∇_W` of the symbols: their derivative in the direction `W`. -/
noncomputable def dConn (A B : ℝ → ℝ) (p W X Y : E) (k : Fin 4) : ℝ :=
  ![(deriv (deriv A) (x b 1 p) / (2 * A (x b 1 p)) -
        deriv A (x b 1 p) ^ 2 / (2 * A (x b 1 p) ^ 2)) * x b 1 W *
        (x b 1 X * x b 0 Y + x b 0 X * x b 1 Y),
    (deriv (deriv A) (x b 1 p) / (2 * B (x b 1 p)) -
        deriv A (x b 1 p) * deriv B (x b 1 p) / (2 * B (x b 1 p) ^ 2)) * x b 1 W *
        (x b 0 X * x b 0 Y) +
      (deriv (deriv B) (x b 1 p) / (2 * B (x b 1 p)) -
        deriv B (x b 1 p) ^ 2 / (2 * B (x b 1 p) ^ 2)) * x b 1 W * (x b 1 X * x b 1 Y) -
      (1 / B (x b 1 p) - x b 1 p * deriv B (x b 1 p) / B (x b 1 p) ^ 2) * x b 1 W *
        (x b 2 X * x b 2 Y + sin (x b 2 p) ^ 2 * (x b 3 X * x b 3 Y)) -
      x b 1 p / B (x b 1 p) * (2 * sin (x b 2 p) * cos (x b 2 p) * x b 2 W *
        (x b 3 X * x b 3 Y)),
    -(x b 1 W * (x b 1 X * x b 2 Y + x b 2 X * x b 1 Y)) / x b 1 p ^ 2 -
      (cos (x b 2 p) ^ 2 - sin (x b 2 p) ^ 2) * x b 2 W * (x b 3 X * x b 3 Y),
    -(x b 1 W * (x b 1 X * x b 3 Y + x b 3 X * x b 1 Y)) / x b 1 p ^ 2 -
      (1 + (cos (x b 2 p) / sin (x b 2 p)) ^ 2) * x b 2 W *
        (x b 2 X * x b 3 Y + x b 3 X * x b 2 Y)] k

theorem fderiv_conn (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {p : E} (hp : p ∈ region b V)
    (W X Y : E) (k : Fin 4) :
    fderiv ℝ (fun q => conn b A B q X Y k) p W = dConn b A B p W X Y k := by
  obtain ⟨hr, ha, hb⟩ := h0 _ hp.1
  have hs := hp.2
  have h1 : HasFDerivAt (fun p => x b 1 p) (x b 1) p := (x b 1).hasFDerivAt
  have h2 : HasFDerivAt (fun p => x b 2 p) (x b 2) p := (x b 2).hasFDerivAt
  have d1 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f V →
      HasDerivAt f (deriv f (x b 1 p)) (x b 1 p) := fun hf =>
    ((hf.contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by norm_num)).hasDerivAt
  have d2 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f V →
      HasDerivAt (deriv f) (deriv (deriv f) (x b 1 p)) (x b 1 p) := fun hf =>
    (((hf.deriv_of_isOpen (m := 1) hV (by norm_num)).contDiffAt
      (hV.mem_nhds hp.1)).differentiableAt (by norm_num)).hasDerivAt
  have e1 : HasDerivAt (fun r => deriv A r / (2 * A r)) (deriv (deriv A) (x b 1 p) /
      (2 * A (x b 1 p)) - deriv A (x b 1 p) ^ 2 / (2 * A (x b 1 p) ^ 2)) (x b 1 p) :=
    ((d2 hA).fun_div ((d1 hA).const_mul 2) (by simp [ha])).congr_deriv (by field_simp)
  have e2 : HasDerivAt (fun r => deriv A r / (2 * B r)) (deriv (deriv A) (x b 1 p) /
      (2 * B (x b 1 p)) - deriv A (x b 1 p) * deriv B (x b 1 p) / (2 * B (x b 1 p) ^ 2))
      (x b 1 p) :=
    ((d2 hA).fun_div ((d1 hB).const_mul 2) (by simp [hb])).congr_deriv (by field_simp)
  have e3 : HasDerivAt (fun r => deriv B r / (2 * B r)) (deriv (deriv B) (x b 1 p) /
      (2 * B (x b 1 p)) - deriv B (x b 1 p) ^ 2 / (2 * B (x b 1 p) ^ 2)) (x b 1 p) :=
    ((d2 hB).fun_div ((d1 hB).const_mul 2) (by simp [hb])).congr_deriv (by field_simp)
  have e4 : HasDerivAt (fun r => r / B r) (1 / B (x b 1 p) -
      x b 1 p * deriv B (x b 1 p) / B (x b 1 p) ^ 2) (x b 1 p) :=
    ((hasDerivAt_id' _).fun_div (d1 hB) hb).congr_deriv (by field_simp)
  have e5 : HasDerivAt (fun θ => cos θ / sin θ) (-(1 + (cos (x b 2 p) / sin (x b 2 p)) ^ 2))
      (x b 2 p) :=
    ((hasDerivAt_cos _).fun_div (hasDerivAt_sin _) hs).congr_deriv (by field_simp; ring)
  have h3 := (hasDerivAt_sin (x b 2 p)).comp_hasFDerivAt p h2
  have h4 := (hasDerivAt_cos (x b 2 p)).comp_hasFDerivAt p h2
  fin_cases k
  · have h : HasFDerivAt (fun q => conn b A B q X Y 0) _ p :=
      (e1.comp_hasFDerivAt p h1).mul_const _
    change fderiv ℝ (fun q => conn b A B q X Y 0) p W = _
    rw [h.fderiv]; simp [dConn]; ring
  · have h : HasFDerivAt (fun q => conn b A B q X Y 1) _ p :=
      (((e2.comp_hasFDerivAt p h1).mul_const _).add ((e3.comp_hasFDerivAt p h1).mul_const _)).sub
        ((e4.comp_hasFDerivAt p h1).mul (((h3.pow 2).mul_const _).const_add _))
    change fderiv ℝ (fun q => conn b A B q X Y 1) p W = _
    rw [h.fderiv]; simp [dConn]; ring
  · have h : HasFDerivAt (fun q => conn b A B q X Y 2) _ p :=
      (((hasDerivAt_inv hr).comp_hasFDerivAt p h1).const_mul
        (x b 1 X * x b 2 Y + x b 2 X * x b 1 Y)).sub ((h3.mul h4).mul_const _)
    change fderiv ℝ (fun q => conn b A B q X Y 2) p W = _
    rw [h.fderiv]; simp [dConn]; ring
  · have h : HasFDerivAt (fun q => conn b A B q X Y 3) _ p :=
      (((hasDerivAt_inv hr).comp_hasFDerivAt p h1).const_mul
        (x b 1 X * x b 3 Y + x b 3 X * x b 1 Y)).add
        ((e5.comp_hasFDerivAt p h2).mul_const _)
    change fderiv ℝ (fun q => conn b A B q X Y 3) p W = _
    rw [h.fderiv]; simp [dConn]; ring

theorem fderiv_Γ (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {p : E} (hp : p ∈ region b V)
    (W X Y : E) (k : Fin 4) :
    x b k (fderiv ℝ (Riemann.Γ (static b A B)) p W X Y) = dConn b A B p W X Y k := by
  have hd := ((static_isMetric b hV h0 hA hB).differentiableAt_Γ hp).hasFDerivAt
  have h := (x b k).hasFDerivAt.comp p
    ((hd.clm_apply (hasFDerivAt_const X p)).clm_apply (hasFDerivAt_const Y p))
  have e : (fun q => x b k (Riemann.Γ (static b A B) q X Y)) =ᶠ[𝓝 p]
      fun q => conn b A B q X Y k := by
    filter_upwards [(region_open b hV).mem_nhds hp] with q hq
    exact static_Γ b hV h0 hA hB hq X Y k
  have h' : fderiv ℝ (fun q => x b k (Riemann.Γ (static b A B) q X Y)) p W =
      x b k (fderiv ℝ (Riemann.Γ (static b A B)) p W X Y) := by
    change fderiv ℝ (x b k ∘ fun q => Riemann.Γ (static b A B) q X Y) p W = _
    rw [h.fderiv]; simp
  rw [← h', e.fderiv_eq, fderiv_conn b hV h0 hA hB hp]

/-- **The Ricci tensor of `-A dt² + B dr² + r² (dθ² + sin² θ dφ²)`.** -/
theorem static_Ric (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {p : E} (hp : p ∈ region b V) (Y Z : E)
    {r a a₁ a₂ β β₁ : ℝ} (hr : x b 1 p = r) (ha : A r = a) (ha₁ : deriv A r = a₁)
    (ha₂ : deriv (deriv A) r = a₂) (hβ : B r = β) (hβ₁ : deriv B r = β₁) :
    Riemann.Ric (static b A B) p Y Z =
      (a₂ / (2 * β) - a₁ / (4 * β) * (a₁ / a + β₁ / β) + a₁ / (r * β)) * (x b 0 Y * x b 0 Z) +
      (-(a₂ / (2 * a)) + a₁ / (4 * a) * (a₁ / a + β₁ / β) + β₁ / (r * β)) *
        (x b 1 Y * x b 1 Z) +
      (1 - 1 / β - r / (2 * β) * (a₁ / a - β₁ / β)) *
        (x b 2 Y * x b 2 Z + sin (x b 2 p) ^ 2 * (x b 3 Y * x b 3 Z)) := by
  obtain ⟨h1, h2, h3⟩ := h0 _ hp.1
  have hs := hp.2
  rw [Riemann.Ric_basis b]
  change ∑ i, x b i (Riemann.R (static b A B) p (b i) Y Z) = _
  simp only [Riemann.R_apply, map_add, map_sub, fderiv_Γ b hV h0 hA hB hp,
    static_Γ b hV h0 hA hB hp, Fin.sum_univ_four]
  subst hr ha ha₁ ha₂ hβ hβ₁
  simp [conn, dConn, static_Γ b hV h0 hA hB hp, x_basis]
  field_simp
  ring

/-- The factor `1 - r_s/r - Λ r²/3` of Schwarzschild and Kottler. -/
noncomputable def kottler (rs lam r : ℝ) : ℝ := 1 - rs / r - lam * r ^ 2 / 3

theorem kottler_deriv (rs lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kottler rs lam) (rs / r ^ 2 - 2 * lam * r / 3) r :=
  (((((hasDerivAt_inv hr).const_mul rs).const_sub 1).sub
    (((hasDerivAt_pow 2 r).const_mul lam).div_const 3))).congr_deriv (by
      simp; field_simp)

theorem kottler_deriv₂ (rs lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (kottler rs lam)) (-(2 * rs / r ^ 3) - 2 * lam / 3) r := by
  have h : HasDerivAt (fun r => rs * (r ^ 2)⁻¹ - 2 * lam / 3 * r)
      (-(2 * rs / r ^ 3) - 2 * lam / 3) r :=
    ((((hasDerivAt_pow 2 r).fun_inv (pow_ne_zero 2 hr)).const_mul rs).sub
      ((hasDerivAt_id' r).const_mul (2 * lam / 3))).congr_deriv (by simp; field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hr] with q hq
  rw [(kottler_deriv rs lam hq).deriv]; ring

omit [FiniteDimensional ℝ E] in
/-- The two coefficients of Schwarzschild's and Kottler's metric with their derivatives. -/
theorem kottler_values (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0) {c rs lam : ℝ}
    (h : ∀ r ∈ V, (B r)⁻¹ = 1 - rs / r - lam * r ^ 2 / 3 ∧ A r = c * (B r)⁻¹) {r : ℝ}
    (hp : r ∈ V) :
    c ≠ 0 ∧ kottler rs lam r ≠ 0 ∧ A r = c * kottler rs lam r ∧
      deriv A r = c * (rs / r ^ 2 - 2 * lam * r / 3) ∧
      deriv (deriv A) r = c * (-(2 * rs / r ^ 3) - 2 * lam / 3) ∧ B r = (kottler rs lam r)⁻¹ ∧
      deriv B r = -(rs / r ^ 2 - 2 * lam * r / 3) / kottler rs lam r ^ 2 := by
  obtain ⟨hr, ha, hb⟩ := h0 _ hp
  have hF0 : kottler rs lam r ≠ 0 := by
    rw [kottler, ← (h r hp).1]; exact inv_ne_zero hb
  have eA : A =ᶠ[𝓝 r] fun r => c * kottler rs lam r := by
    filter_upwards [hV.mem_nhds hp] with q hq
    rw [(h q hq).2, (h q hq).1, kottler]
  have eB : B =ᶠ[𝓝 r] fun r => (kottler rs lam r)⁻¹ := by
    filter_upwards [hV.mem_nhds hp] with q hq
    rw [kottler, ← (h q hq).1, inv_inv]
  have k1 := kottler_deriv rs lam hr
  refine ⟨?_, hF0, eA.eq_of_nhds, ?_, ?_, eB.eq_of_nhds, ?_⟩
  · rintro rfl
    exact ha (by rw [(h _ hp).2, zero_mul])
  · rw [eA.deriv_eq]; exact (k1.const_mul c).deriv
  · have : deriv A =ᶠ[𝓝 r] fun r => c * deriv (kottler rs lam) r := by
      filter_upwards [eA.eventuallyEq_nhds, isOpen_ne.mem_nhds hr] with q hq hq0
      rw [hq.deriv_eq]
      exact ((kottler_deriv rs lam hq0).const_mul c).deriv.trans
        (by rw [(kottler_deriv rs lam hq0).deriv])
    rw [this.deriv_eq]; exact ((kottler_deriv₂ rs lam hr).const_mul c).deriv
  · rw [eB.deriv_eq]; exact (k1.fun_inv hF0).deriv

/-- **The metrics of Schwarzschild and Kottler solve Einstein's equation in the vacuum**,
`Ric = Λ g`; for `Λ = 0` the Ricci tensor is zero. -/
theorem kottler_solves (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {c rs lam : ℝ}
    (h : ∀ r ∈ V, (B r)⁻¹ = 1 - rs / r - lam * r ^ 2 / 3 ∧ A r = c * (B r)⁻¹) {p : E}
    (hp : p ∈ region b V) :
    Riemann.Ric (static b A B) p = lam • static b A B p := by
  have hr := (h0 _ hp.1).1
  obtain ⟨hc, hF, a0, a1, a2, b0, b1⟩ := kottler_values hV h0 h hp.1
  ext Y Z
  rw [static_Ric b hV h0 hA hB hp Y Z rfl a0 a1 a2 b0 b1, smul_apply, smul_apply, static,
    diag_apply, Fin.sum_univ_four]
  simp only [coeff, a0, b0, smul_eq_mul, Matrix.cons_val]
  have e : rs = (1 - kottler rs lam (x b 1 p) - lam * x b 1 p ^ 2 / 3) * x b 1 p := by
    rw [kottler]; field_simp; ring
  clear a0 a1 a2 b0 b1
  generalize kottler rs lam (x b 1 p) = F at *
  subst e
  field_simp
  ring

/-- **Schwarzschild's theorem** (1916; Kottler 1918 for `Λ ≠ 0`). Among the static, spherically
symmetric metrics `-A dt² + B dr² + r² (dθ² + sin² θ dφ²)` over an interval of radii the
solutions of `Ric = Λ g` are exactly those with `1/B = 1 - r_s/r - Λ r²/3` and `A = c/B`; the
constant `c` is the unit of `t`. -/
theorem schwarzschild (hV : IsOpen V) (hc : IsPreconnected V)
    (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0) (hA : ContDiffOn ℝ 2 A V)
    (hB : ContDiffOn ℝ 2 B V) (lam : ℝ) :
    (∀ p ∈ region b V, Riemann.Ric (static b A B) p = lam • static b A B p) ↔
      ∃ c rs, ∀ r ∈ V, (B r)⁻¹ = 1 - rs / r - lam * r ^ 2 / 3 ∧ A r = c * (B r)⁻¹ := by
  refine ⟨fun h => ?_, fun ⟨c, rs, h⟩ p hp => kottler_solves b hV h0 hA hB h hp⟩
  have d1 : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f V → ∀ r ∈ V, HasDerivAt f (deriv f r) r :=
    fun hf r hr => ((hf.contDiffAt (hV.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have key : ∀ r ∈ V, deriv A r * B r + A r * deriv B r = 0 ∧
      1 / B r - r * deriv B r / B r ^ 2 = 1 - lam * r ^ 2 := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := h0 r hr
    have x1 : x b 1 (r • b 1 + (π / 2) • b 2) = r := by simp [x_basis]
    have x2 : x b 2 (r • b 1 + (π / 2) • b 2) = π / 2 := by simp [x_basis]
    have hp : r • b 1 + (π / 2) • b 2 ∈ region b V := ⟨by rwa [x1], by rw [x2]; simp⟩
    have H : ∀ Y Z, Riemann.Ric (static b A B) (r • b 1 + (π / 2) • b 2) Y Z =
        lam * static b A B (r • b 1 + (π / 2) • b 2) Y Z := fun Y Z => by rw [h _ hp]; rfl
    have H0 := H (b 0) (b 0)
    have H1 := H (b 1) (b 1)
    have H2 := H (b 2) (b 2)
    rw [static_Ric b hV h0 hA hB hp _ _ x1 rfl rfl rfl rfl rfl, static, diag_basis] at H0 H1 H2
    simp only [x_basis, coeff, x1, Matrix.cons_val, ↓reduceIte, mul_one, mul_zero, zero_ne_one,
      one_ne_zero, zero_add, add_zero, Fin.isValue, Fin.reduceEq] at H0 H1 H2
    have k1 : deriv A r * B r + A r * deriv B r = 0 := by
      have e : (deriv (deriv A) r / (2 * B r) - deriv A r / (4 * B r) *
          (deriv A r / A r + deriv B r / B r) + deriv A r / (r * B r)) * B r +
          (-(deriv (deriv A) r / (2 * A r)) + deriv A r / (4 * A r) *
          (deriv A r / A r + deriv B r / B r) + deriv B r / (r * B r)) * A r =
          (deriv A r * B r + A r * deriv B r) / (r * B r) := by field_simp; ring
      rw [H0, H1] at e
      have e' : (deriv A r * B r + A r * deriv B r) / (r * B r) = 0 := by rw [← e]; ring
      exact (div_eq_zero_iff.1 e').resolve_right (mul_ne_zero h1 h3)
    refine ⟨k1, ?_⟩
    have k2 : deriv A r / A r = -(deriv B r / B r) := by field_simp; linear_combination k1
    rw [k2] at H2
    have e : 1 - 1 / B r - r / (2 * B r) * (-(deriv B r / B r) - deriv B r / B r) =
        1 - (1 / B r - r * deriv B r / B r ^ 2) := by field_simp; ring
    linear_combination e - H2
  rcases V.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · exact ⟨0, 0, fun r hr => hr.elim⟩
  have g1 : ∀ r ∈ V, HasDerivAt (fun r => A r * B r) 0 r := fun r hr =>
    ((d1 hA r hr).fun_mul (d1 hB r hr)).congr_deriv (key r hr).1
  have g2 : ∀ r ∈ V, HasDerivAt (fun r => r / B r - r + lam * r ^ 3 / 3) 0 r := fun r hr =>
    ((((hasDerivAt_id' r).fun_div (d1 hB r hr) (h0 r hr).2.2).sub (hasDerivAt_id' r)).add
      (((hasDerivAt_pow 3 r).const_mul lam).div_const 3)).congr_deriv (by
        have h3 := (h0 r hr).2.2
        have e : (1 * B r - r * deriv B r) / B r ^ 2 = 1 / B r - r * deriv B r / B r ^ 2 := by
          field_simp
        rw [e, (key r hr).2]; push_cast; ring)
  have c1 : ∀ r ∈ V, A r * B r = A r₀ * B r₀ := fun r hr =>
    hV.is_const_of_deriv_eq_zero hc (fun q hq => (g1 q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (g1 q hq).deriv) hr hr₀
  have c2 : ∀ r ∈ V, r / B r - r + lam * r ^ 3 / 3 = r₀ / B r₀ - r₀ + lam * r₀ ^ 3 / 3 :=
    fun r hr => hV.is_const_of_deriv_eq_zero hc
      (fun q hq => (g2 q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (g2 q hq).deriv) hr hr₀
  refine ⟨A r₀ * B r₀, -(r₀ / B r₀ - r₀ + lam * r₀ ^ 3 / 3), fun r hr => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, -, h3⟩ := h0 r hr
    rw [← c2 r hr]; field_simp; ring
  · rw [← c1 r hr, mul_inv_cancel_right₀ (h0 r hr).2.2]

/-- **The curvatures of the six coordinate planes** of `-A dt² + B dr² + r² (dθ² + sin² θ dφ²)`. -/
theorem static_sec (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {p : E} (hp : p ∈ region b V)
    {r a a₁ a₂ β β₁ : ℝ} (hr : x b 1 p = r) (ha : A r = a) (ha₁ : deriv A r = a₁)
    (ha₂ : deriv (deriv A) r = a₂) (hβ : B r = β) (hβ₁ : deriv B r = β₁) :
    Riemann.sec (static b A B) p (b 0) (b 1) =
        -(a₂ / (2 * a * β)) + a₁ / (4 * a * β) * (a₁ / a + β₁ / β) ∧
      Riemann.sec (static b A B) p (b 0) (b 2) = -(a₁ / (2 * r * a * β)) ∧
      Riemann.sec (static b A B) p (b 0) (b 3) = -(a₁ / (2 * r * a * β)) ∧
      Riemann.sec (static b A B) p (b 1) (b 2) = β₁ / (2 * r * β ^ 2) ∧
      Riemann.sec (static b A B) p (b 1) (b 3) = β₁ / (2 * r * β ^ 2) ∧
      Riemann.sec (static b A B) p (b 2) (b 3) = (1 - 1 / β) / r ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h0 _ hp.1
  have hs := hp.2
  have hR : ∀ i j : Fin 4, Riemann.sec (static b A B) p (b i) (b j) =
      coeff b A B i p * x b i (Riemann.R (static b A B) p (b i) (b j) (b j)) /
        (coeff b A B i p * coeff b A B j p - (coeff b A B j p * x b j (b i)) ^ 2) := by
    intro i j
    rw [Riemann.sec, static, diag_basis, diag_basis, diag_basis, diag_basis]
    simp [x_basis]
  subst hr ha ha₁ ha₂ hβ hβ₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hR]
    simp only [Riemann.R_apply, map_add, map_sub, fderiv_Γ b hV h0 hA hB hp,
      static_Γ b hV h0 hA hB hp]
    simp [conn, dConn, coeff, static_Γ b hV h0 hA hB hp, x_basis]
    first
      | (field_simp; ring)
      | field_simp

/-- **Tides in the vacuum.** With `κ = r_s/(2r³)` the planes `(t, r)` and `(θ, φ)` have the
curvature `2κ + Λ/3`, the other four `-κ + Λ/3`. -/
theorem kottler_sec (hV : IsOpen V) (h0 : ∀ r ∈ V, r ≠ 0 ∧ A r ≠ 0 ∧ B r ≠ 0)
    (hA : ContDiffOn ℝ 2 A V) (hB : ContDiffOn ℝ 2 B V) {c rs lam : ℝ}
    (h : ∀ r ∈ V, (B r)⁻¹ = 1 - rs / r - lam * r ^ 2 / 3 ∧ A r = c * (B r)⁻¹) {p : E}
    (hp : p ∈ region b V) {r κ : ℝ} (hr : x b 1 p = r) (hκ : κ = rs / (2 * r ^ 3)) :
    Riemann.sec (static b A B) p (b 0) (b 1) = 2 * κ + lam / 3 ∧
      Riemann.sec (static b A B) p (b 0) (b 2) = -κ + lam / 3 ∧
      Riemann.sec (static b A B) p (b 0) (b 3) = -κ + lam / 3 ∧
      Riemann.sec (static b A B) p (b 1) (b 2) = -κ + lam / 3 ∧
      Riemann.sec (static b A B) p (b 1) (b 3) = -κ + lam / 3 ∧
      Riemann.sec (static b A B) p (b 2) (b 3) = 2 * κ + lam / 3 := by
  have h1 := (h0 _ hp.1).1
  obtain ⟨hc, hF, a0, a1, a2, b0, b1⟩ := kottler_values hV h0 h hp.1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := static_sec b hV h0 hA hB hp rfl a0 a1 a2 b0 b1
  rw [s1, s2, s3, s4, s5, s6]
  subst hr hκ
  have e : 1 - 1 / (kottler rs lam (x b 1 p))⁻¹ = rs / x b 1 p + lam * x b 1 p ^ 2 / 3 := by
    rw [one_div, inv_inv, kottler]; ring
  clear a0 a1 a2 b0 b1 s1 s2 s3 s4 s5 s6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · rw [e]; field_simp

end Static

section Expanding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Module.Basis (Fin 4) ℝ E) {a : ℝ → ℝ} {c : ℝ} {I : Set ℝ}

/-- The coefficients `-c²`, `a(t)²`, `a(t)²`, `a(t)²`; the coordinates are `(t, x, y, z)`. -/
noncomputable def scale (c : ℝ) (a : ℝ → ℝ) (i : Fin 4) (p : E) : ℝ :=
  if i = 0 then -c ^ 2 else a (x b 0 p) ^ 2

/-- The flat expanding universe `-c² dt² + a(t)² (dx² + dy² + dz²)`. -/
noncomputable def expanding (c : ℝ) (a : ℝ → ℝ) : E → E →L[ℝ] E →L[ℝ] ℝ := diag b (scale b c a)

theorem scale_smooth (ha : ContDiffOn ℝ 2 a I) (i : Fin 4) :
    ContDiffOn ℝ 2 (scale b c a i) {p | x b 0 p ∈ I} := by
  have h : ContDiffOn ℝ 2 (fun p => a (x b 0 p) ^ 2) {p | x b 0 p ∈ I} :=
    (ha.comp (x b 0).contDiff.contDiffOn fun p hp => hp).pow 2
  by_cases h0 : i = 0
  · subst h0; exact contDiffOn_const
  · have e : scale b c a i = fun p => a (x b 0 p) ^ 2 := by funext q; simp [scale, h0]
    rw [e]; exact h

theorem scale_ne (hc : c ≠ 0) (h0 : ∀ t ∈ I, a t ≠ 0) {p : E} (hp : x b 0 p ∈ I) (i : Fin 4) :
    scale b c a i p ≠ 0 := by
  by_cases h : i = 0 <;> simp [scale, h, hc, h0 _ hp]

theorem expanding_isMetric (hI : IsOpen I) (hc : c ≠ 0) (h0 : ∀ t ∈ I, a t ≠ 0)
    (ha : ContDiffOn ℝ 2 a I) : Riemann.IsMetric (expanding b c a) {p | x b 0 p ∈ I} :=
  isMetric_diag b (hI.preimage (x b 0).continuous) (fun _ hp => scale_ne b hc h0 hp)
    (scale_smooth b ha)

theorem fderiv_scale (hI : IsOpen I) (ha : ContDiffOn ℝ 2 a I) {p : E} (hp : x b 0 p ∈ I)
    (i : Fin 4) (X : E) : fderiv ℝ (scale b c a i) p X =
      if i = 0 then 0 else 2 * a (x b 0 p) * deriv a (x b 0 p) * x b 0 X := by
  have h1 : HasDerivAt a (deriv a (x b 0 p)) (x b 0 p) :=
    ((ha.contDiffAt (hI.mem_nhds hp)).differentiableAt (by norm_num)).hasDerivAt
  by_cases h0 : i = 0
  · subst h0
    have : scale b c a 0 = fun _ => -c ^ 2 := rfl
    rw [this]; simp
  · have : scale b c a i = fun p => a (x b 0 p) ^ 2 := by funext q; simp [scale, h0]
    have h : HasFDerivAt (fun p => a (x b 0 p) ^ 2) _ p :=
      (h1.comp_hasFDerivAt p (x b 0).hasFDerivAt).pow 2
    rw [this, h.fderiv]; simp [h0]; ring

/-- **The symbols of the expanding universe**: `Γᵗ_xx = a a'/c²` and `Γˣ_tx = a'/a`. -/
theorem expanding_Γ (hI : IsOpen I) (hc : c ≠ 0) (h0 : ∀ t ∈ I, a t ≠ 0)
    (ha : ContDiffOn ℝ 2 a I) {p : E} (hp : x b 0 p ∈ I) (X Y : E) (k : Fin 4) :
    x b k (Riemann.Γ (expanding b c a) p X Y) =
      if k = 0 then a (x b 0 p) * deriv a (x b 0 p) / c ^ 2 *
          (x b 1 X * x b 1 Y + x b 2 X * x b 2 Y + x b 3 X * x b 3 Y)
        else deriv a (x b 0 p) / a (x b 0 p) * (x b 0 X * x b k Y + x b k X * x b 0 Y) := by
  have h2 := h0 _ hp
  rw [expanding, Γ_diag b (hI.preimage (x b 0).continuous) (fun _ hp => scale_ne b hc h0 hp)
    (scale_smooth b ha) hp]
  simp only [fderiv_scale b hI ha hp, Fin.sum_univ_four]
  fin_cases k <;> simp [scale, x_basis] <;> field_simp
  ring

theorem fderiv_expanding_Γ (hI : IsOpen I) (hc : c ≠ 0) (h0 : ∀ t ∈ I, a t ≠ 0)
    (ha : ContDiffOn ℝ 2 a I) {p : E} (hp : x b 0 p ∈ I) (W X Y : E) (k : Fin 4) :
    x b k (fderiv ℝ (Riemann.Γ (expanding b c a)) p W X Y) =
      if k = 0 then (deriv a (x b 0 p) ^ 2 + a (x b 0 p) * deriv (deriv a) (x b 0 p)) / c ^ 2 *
          x b 0 W * (x b 1 X * x b 1 Y + x b 2 X * x b 2 Y + x b 3 X * x b 3 Y)
        else (deriv (deriv a) (x b 0 p) / a (x b 0 p) - (deriv a (x b 0 p) / a (x b 0 p)) ^ 2) *
          x b 0 W * (x b 0 X * x b k Y + x b k X * x b 0 Y) := by
  have h2 := h0 _ hp
  have d1 : HasDerivAt a (deriv a (x b 0 p)) (x b 0 p) :=
    ((ha.contDiffAt (hI.mem_nhds hp)).differentiableAt (by norm_num)).hasDerivAt
  have d2 : HasDerivAt (deriv a) (deriv (deriv a) (x b 0 p)) (x b 0 p) :=
    (((ha.deriv_of_isOpen (m := 1) hI (by norm_num)).contDiffAt
      (hI.mem_nhds hp)).differentiableAt (by norm_num)).hasDerivAt
  have hU := hI.preimage (x b 0).continuous
  have hd := ((expanding_isMetric b hI hc h0 ha).differentiableAt_Γ hp).hasFDerivAt
  have h := (x b k).hasFDerivAt.comp p
    ((hd.clm_apply (hasFDerivAt_const X p)).clm_apply (hasFDerivAt_const Y p))
  have h' : fderiv ℝ (fun q => x b k (Riemann.Γ (expanding b c a) q X Y)) p W =
      x b k (fderiv ℝ (Riemann.Γ (expanding b c a)) p W X Y) := by
    change fderiv ℝ (x b k ∘ fun q => Riemann.Γ (expanding b c a) q X Y) p W = _
    rw [h.fderiv]; simp
  rw [← h']
  by_cases hk : k = 0
  · subst hk
    have e : (fun q => x b 0 (Riemann.Γ (expanding b c a) q X Y)) =ᶠ[𝓝 p] fun q =>
        a (x b 0 q) * deriv a (x b 0 q) / c ^ 2 *
          (x b 1 X * x b 1 Y + x b 2 X * x b 2 Y + x b 3 X * x b 3 Y) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [expanding_Γ b hI hc h0 ha hq]; simp
    have g : HasFDerivAt (fun q => a (x b 0 q) * deriv a (x b 0 q) / c ^ 2 *
          (x b 1 X * x b 1 Y + x b 2 X * x b 2 Y + x b 3 X * x b 3 Y)) _ p :=
      (((d1.fun_mul d2).div_const (c ^ 2)).comp_hasFDerivAt p (x b 0).hasFDerivAt).mul_const _
    rw [e.fderiv_eq, g.fderiv]; simp; ring
  · have e : (fun q => x b k (Riemann.Γ (expanding b c a) q X Y)) =ᶠ[𝓝 p] fun q =>
        deriv a (x b 0 q) / a (x b 0 q) * (x b 0 X * x b k Y + x b k X * x b 0 Y) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      rw [expanding_Γ b hI hc h0 ha hq]; simp [hk]
    have g : HasFDerivAt (fun q => deriv a (x b 0 q) / a (x b 0 q) *
          (x b 0 X * x b k Y + x b k X * x b 0 Y)) _ p :=
      ((d2.fun_div d1 h2).comp_hasFDerivAt p (x b 0).hasFDerivAt).mul_const _
    rw [e.fderiv_eq, g.fderiv]; simp [hk]; field_simp

/-- **The Ricci tensor of the flat expanding universe.** -/
theorem expanding_Ric (hI : IsOpen I) (hc : c ≠ 0) (h0 : ∀ t ∈ I, a t ≠ 0)
    (ha : ContDiffOn ℝ 2 a I) {p : E} (hp : x b 0 p ∈ I) (Y Z : E) {s s₁ s₂ : ℝ}
    (h : a (x b 0 p) = s) (h₁ : deriv a (x b 0 p) = s₁) (h₂ : deriv (deriv a) (x b 0 p) = s₂) :
    Riemann.Ric (expanding b c a) p Y Z = -(3 * s₂ / s) * (x b 0 Y * x b 0 Z) +
      (s * s₂ + 2 * s₁ ^ 2) / c ^ 2 *
        (x b 1 Y * x b 1 Z + x b 2 Y * x b 2 Z + x b 3 Y * x b 3 Z) := by
  have h3 := h0 _ hp
  rw [Riemann.Ric_basis b]
  change ∑ i, x b i (Riemann.R (expanding b c a) p (b i) Y Z) = _
  simp only [Riemann.R_apply, map_add, map_sub, fderiv_expanding_Γ b hI hc h0 ha hp,
    expanding_Γ b hI hc h0 ha hp, Fin.sum_univ_four]
  subst h h₁ h₂
  simp [x_basis]
  field_simp
  ring

end Expanding

end Vacuum
