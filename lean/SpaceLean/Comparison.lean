import Mathlib

/-!
# Comparison geometry in the model case (lesson `local_curvature_quantum_gravity`)

In a space of constant curvature `K` the distance between neighbouring geodesics from a point is the
model function `s_K`: `sin r` for `K = 1`, `r` for `K = 0` and `sinh r` for `K = -1`. Each solves
Jacobi's equation `J'' + K J = 0`, and a circle of radius `r` has circumference `2π s_K(r)`.

Mathlib has Riemannian metrics and the Levi-Civita connection, but no geodesics, exponential map or
curvature tensor yet, so the comparison theorems of Rauch, Bishop–Gromov and Toponogov cannot be
stated here. This file checks their model case:

* the three model functions solve Jacobi's equation;
* `2π sin r ≤ 2π r ≤ 2π sinh r` for `r ≥ 0` (circles on the sphere, plane and hyperbolic plane);
* the bounds `1 - r²/6 ≤ sin r / r` and `1 + r²/6 ≤ sinh r / r`, which show the slope `-K/6`;
* the area bound `cos r ≤ 1 - r²/2 + r⁴/24`, i.e. a spherical cap of radius `r` has area
  `2π (1 - cos r) ≥ π r² (1 - r²/12)`.
-/

open Real

/-- `K = 1`: the sphere's model function `sin` solves Jacobi's equation `J'' + J = 0`. -/
theorem jacobi_sphere (r : ℝ) : deriv (deriv sin) r + sin r = 0 := by
  simp [Real.deriv_sin, Real.deriv_cos']

/-- `K = 0`: the plane's model function `r ↦ r` solves `J'' = 0`. -/
theorem jacobi_plane (r : ℝ) : deriv (deriv fun t : ℝ => t) r = 0 := by
  simp

/-- `K = -1`: the hyperbolic plane's model function `sinh` solves `J'' - J = 0`. -/
theorem jacobi_hyperbolic (r : ℝ) : deriv (deriv sinh) r - sinh r = 0 := by
  simp [Real.deriv_sinh, Real.deriv_cosh]

/-- Circles in the three model planes: for `r ≥ 0`, `2π sin r ≤ 2π r ≤ 2π sinh r`. -/
theorem circle_comparison {r : ℝ} (hr : 0 ≤ r) :
    2 * π * sin r ≤ 2 * π * r ∧ 2 * π * r ≤ 2 * π * sinh r :=
  ⟨mul_le_mul_of_nonneg_left (sin_le hr) (by positivity),
    mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hr) (by positivity)⟩

/-- On the unit sphere (`K = 1`) the circumference ratio `sin r / r` lies between `1 - r²/6` and `1`. -/
theorem circle_ratio_sphere {r : ℝ} (hr : 0 < r) :
    1 - r ^ 2 / 6 ≤ sin r / r ∧ sin r / r ≤ 1 := by
  constructor
  · rw [le_div_iff₀ hr]
    nlinarith [sin_ge_sub_cube hr.le]
  · rw [div_le_one hr]
    exact sin_le hr.le

/-- `1 + t²/2 ≤ cosh t` for `t ≥ 0`. -/
theorem one_add_sq_div_two_le_cosh {t : ℝ} (ht : 0 ≤ t) : 1 + t ^ 2 / 2 ≤ cosh t := by
  let f : ℝ → ℝ := fun x => cosh x - (1 + x ^ 2 / 2)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have hd : deriv f x = sinh x - x := by
      simp (disch := fun_prop) [f]
      ring
    rw [hd]
    linarith [self_le_sinh_iff.mpr (le_of_lt hx)]
  simpa [f] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- `t + t³/6 ≤ sinh t` for `t ≥ 0`. -/
theorem add_cube_div_six_le_sinh {t : ℝ} (ht : 0 ≤ t) : t + t ^ 3 / 6 ≤ sinh t := by
  let f : ℝ → ℝ := fun x => sinh x - (x + x ^ 3 / 6)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have hd : deriv f x = cosh x - (1 + x ^ 2 / 2) := by
      simp (disch := fun_prop) [f]
      ring
    rw [hd]
    linarith [one_add_sq_div_two_le_cosh (le_of_lt hx)]
  simpa [f] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- On the hyperbolic plane (`K = -1`) the circumference ratio `sinh r / r` is at least `1 + r²/6`. -/
theorem circle_ratio_hyperbolic {r : ℝ} (hr : 0 < r) :
    1 + r ^ 2 / 6 ≤ sinh r / r := by
  rw [le_div_iff₀ hr]
  nlinarith [add_cube_div_six_le_sinh hr.le]

/-- The fourth-order bound behind the area formula: `cos r ≤ 1 - r²/2 + r⁴/24` for `r ≥ 0`. -/
theorem cos_le_quartic {r : ℝ} (hr : 0 ≤ r) : cos r ≤ 1 - r ^ 2 / 2 + r ^ 4 / 24 := by
  let f : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have hd : deriv f x = sin x - (x - x ^ 3 / 6) := by
      simp (disch := fun_prop) [f]
      ring
    rw [hd]
    linarith [sin_ge_sub_cube (le_of_lt hx)]
  have := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hr hr
  simp [f] at this
  linarith

/-- A spherical cap of geodesic radius `r ≥ 0` on the unit sphere has area at least `π r² (1 - r²/12)`. -/
theorem cap_area_ge {r : ℝ} (hr : 0 ≤ r) :
    π * r ^ 2 * (1 - r ^ 2 / 12) ≤ 2 * π * (1 - cos r) := by
  have h := cos_le_quartic hr
  have hπ : 0 < π := pi_pos
  nlinarith
