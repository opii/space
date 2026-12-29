/-
The Ricci flow in numbers (lesson `perelman_poincare`).

Mathlib has neither the Ricci tensor of a Riemannian metric nor the Ricci flow, so this file
checks the computations of the page, not the theorems of Hamilton and Perelman:

* an Einstein metric is only rescaled by the flow, and the round sphere is gone in finite time;
* for a left-invariant metric on a group of dimension three the flow is a system of three
  ordinary equations; their right-hand sides come from the frame method of `Thurston.lean`,
  and the solutions and conserved quantities for Nil, Sol, the squashed sphere and the cover of
  `SL(2, ℝ)` are checked;
* on a surface: the law of the area, Hamilton's cigar with its curvature (by
  `ForceCurvature.gaussCurvConformal`), its motion and its potential;
* Perelman's entropy of a Gaussian density on flat space, and the thin balls of the cigar
  times a line.
-/
import Mathlib
import SpaceLean.Thurston
import SpaceLean.ForceCurvature

namespace RicciFlow

noncomputable section

/-! ## An Einstein metric is only rescaled -/

/-- If `Ric(g₀) = λ g₀`, the family `g(t) = (1 - 2λt) g₀` has `dg/dt = -2λ g₀ = -2 Ric(g(t))`,
because the Ricci tensor does not change when the metric is multiplied by a constant. This is
the factor and its derivative. -/
theorem einstein_scale (lam t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - 2 * lam * s) (-2 * lam) t :=
  (((hasDerivAt_id t).const_mul (2 * lam)).const_sub 1).congr_deriv (by ring)

/-- For `λ ≠ 0` the factor vanishes at the time `1/(2λ)`: the end of the flow when `λ > 0`. -/
theorem einstein_life (lam : ℝ) (h : lam ≠ 0) : 1 - 2 * lam * (1 / (2 * lam)) = 0 := by
  field_simp
  ring

/-- The round sphere `Sⁿ` of radius `r` has `Ric = (n - 1)/r² · g`, so `r(t)² = r₀² - 2(n - 1)t`. -/
theorem sphere_radius (n r0 t : ℝ) :
    HasDerivAt (fun s : ℝ => r0 ^ 2 - 2 * (n - 1) * s) (-2 * (n - 1)) t :=
  (((hasDerivAt_id t).const_mul (2 * (n - 1))).const_sub (r0 ^ 2)).congr_deriv (by ring)

/-- It is gone at the time `r₀²/(2(n - 1))`. -/
theorem sphere_life (n r0 : ℝ) (hn : n - 1 ≠ 0) :
    r0 ^ 2 - 2 * (n - 1) * (r0 ^ 2 / (2 * (n - 1))) = 0 := by
  field_simp
  ring

/-- The unit spheres of dimensions two, three and four live `1/2`, `1/4` and `1/6`. -/
theorem sphere_lives :
    (1 : ℝ) ^ 2 / (2 * (2 - 1)) = 1 / 2 ∧ (1 : ℝ) ^ 2 / (2 * (3 - 1)) = 1 / 4 ∧
      (1 : ℝ) ^ 2 / (2 * (4 - 1)) = 1 / 6 := by
  norm_num

/-- The comparison equation `ρ' = kρ²` of the smallest scalar curvature (`k = 2/n`), solved:
`ρ(t) = ρ₀/(1 - kρ₀t)`, which blows up at `t = 1/(kρ₀)`. -/
theorem scalar_comparison (k ρ0 t : ℝ) (h : 1 - k * ρ0 * t ≠ 0) :
    HasDerivAt (fun s : ℝ => ρ0 / (1 - k * ρ0 * s)) (k * (ρ0 / (1 - k * ρ0 * t)) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 - k * ρ0 * s) (-(k * ρ0)) t :=
    (((hasDerivAt_id t).const_mul (k * ρ0)).const_sub 1).congr_deriv (by ring)
  have hq := (hasDerivAt_const t ρ0).div hd h
  exact hq.congr_deriv (by field_simp; ring)

/-- On the round sphere `Sⁿ` the scalar curvature `n(n - 1)/r(t)²` is that solution with
`k = 2/n`: the bound is attained. -/
theorem sphere_scalar (n r0 t : ℝ) (hn : n ≠ 0) (hr : r0 ≠ 0)
    (h : r0 ^ 2 - 2 * (n - 1) * t ≠ 0) :
    n * (n - 1) / (r0 ^ 2 - 2 * (n - 1) * t)
      = n * (n - 1) / r0 ^ 2 / (1 - 2 / n * (n * (n - 1) / r0 ^ 2) * t) := by
  have h2 : 1 - 2 / n * (n * (n - 1) / r0 ^ 2) * t = (r0 ^ 2 - 2 * (n - 1) * t) / r0 ^ 2 := by
    field_simp
  rw [h2]
  field_simp

/-! ## Left-invariant metrics: three ordinary equations -/

/-- The sectional curvatures of the unit frame `e_i = E_i/|E_i|` of a left-invariant metric with
`|E₁| = a`, `|E₂| = b`, `|E₃| = c`, where `[E₂, E₃] = l₁E₁`, `[E₃, E₁] = l₂E₂`, `[E₁, E₂] = l₃E₃`:
the unit frame has the constants `l₁a/(bc)`, `l₂b/(ac)`, `l₃c/(ab)`. -/
def frameK (l1 l2 l3 a b c : ℝ) : ℝ × ℝ × ℝ :=
  Thurston.secK (l1 * a / (b * c)) (l2 * b / (a * c)) (l3 * c / (a * b))

/-- The Ricci curvatures of `e₁`, `e₂`, `e₃`: each is the sum of two sectional curvatures. -/
def ric (l1 l2 l3 a b c : ℝ) : ℝ × ℝ × ℝ :=
  ((frameK l1 l2 l3 a b c).1 + (frameK l1 l2 l3 a b c).2.1,
   (frameK l1 l2 l3 a b c).1 + (frameK l1 l2 l3 a b c).2.2,
   (frameK l1 l2 l3 a b c).2.1 + (frameK l1 l2 l3 a b c).2.2)

/-- The round sphere `S³` of radius `a`: `Ric = (2/a²) g`. -/
theorem round_sphere_ric (a : ℝ) (ha : a ≠ 0) :
    ric 2 2 2 a a a = (2 / a ^ 2, 2 / a ^ 2, 2 / a ^ 2) := by
  simp only [ric, frameK, Thurston.secK, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Nil: the right-hand sides `-2 gᵢ Ric(eᵢ)` of the flow for the squared lengths
`A = a²`, `B = b²`, `C = c²` are `C/B`, `C/A`, `-C²/(AB)`. -/
theorem nil_flow_rhs (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    -2 * a ^ 2 * (ric 0 0 1 a b c).1 = c ^ 2 / b ^ 2 ∧
    -2 * b ^ 2 * (ric 0 0 1 a b c).2.1 = c ^ 2 / a ^ 2 ∧
    -2 * c ^ 2 * (ric 0 0 1 a b c).2.2 = -(c ^ 2) ^ 2 / (a ^ 2 * b ^ 2) := by
  simp only [ric, frameK, Thurston.secK]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Sol with `|E₁| = |E₂|`: only the third length moves, `dC/dt = 4`. -/
theorem sol_flow_rhs (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    -2 * a ^ 2 * (ric 1 (-1) 0 a a c).1 = 0 ∧
    -2 * a ^ 2 * (ric 1 (-1) 0 a a c).2.1 = 0 ∧
    -2 * c ^ 2 * (ric 1 (-1) 0 a a c).2.2 = 4 := by
  simp only [ric, frameK, Thurston.secK]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A squashed sphere (`SU(2)` with `|E₁| = |E₂|`): `dA/dt = -8 + 4C/A`, `dC/dt = -4C²/A²`. -/
theorem su2_flow_rhs (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    -2 * a ^ 2 * (ric 2 2 2 a a c).1 = -8 + 4 * c ^ 2 / a ^ 2 ∧
    -2 * c ^ 2 * (ric 2 2 2 a a c).2.2 = -4 * (c ^ 2) ^ 2 / (a ^ 2) ^ 2 := by
  simp only [ric, frameK, Thurston.secK]
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- The cover of `SL(2, ℝ)` with `|E₁| = |E₂|`: `dA/dt = 2 + C/A`, `dC/dt = -C²/A²`. -/
theorem sl2_flow_rhs (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    -2 * a ^ 2 * (ric 1 1 (-1) a a c).1 = 2 + c ^ 2 / a ^ 2 ∧
    -2 * c ^ 2 * (ric 1 1 (-1) a a c).2.2 = -(c ^ 2) ^ 2 / (a ^ 2) ^ 2 := by
  simp only [ric, frameK, Thurston.secK]
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- Nil with `A = B`: the solution `A = (1 + 3t)^{1/3}`, `C = (1 + 3t)^{-1/3}` of `A' = C/A`,
`C' = -C²/A²`. -/
theorem nil_solution (t : ℝ) (ht : 0 < 1 + 3 * t) :
    HasDerivAt (fun s : ℝ => (1 + 3 * s) ^ (1 / 3 : ℝ))
      ((1 + 3 * t) ^ (-(1 / 3) : ℝ) / (1 + 3 * t) ^ (1 / 3 : ℝ)) t ∧
    HasDerivAt (fun s : ℝ => (1 + 3 * s) ^ (-(1 / 3) : ℝ))
      (-((1 + 3 * t) ^ (-(1 / 3) : ℝ)) ^ 2 / ((1 + 3 * t) ^ (1 / 3 : ℝ)) ^ 2) t := by
  have hin : HasDerivAt (fun s : ℝ => 1 + 3 * s) 3 t :=
    (((hasDerivAt_id t).const_mul 3).const_add 1).congr_deriv (by ring)
  have hu : ((1 + 3 * t) ^ (1 / 3 : ℝ)) ^ 3 = 1 + 3 * t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hpos : 0 < (1 + 3 * t) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hneg : (1 + 3 * t) ^ (-(1 / 3) : ℝ) = ((1 + 3 * t) ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg ht.le _
  constructor
  · refine (hin.rpow_const (Or.inl ht.ne')).congr_deriv ?_
    have e : (1 / 3 : ℝ) - 1 = -(1 / 3) - 1 / 3 := by norm_num
    rw [e, Real.rpow_sub ht]
    ring
  · refine (hin.rpow_const (Or.inl ht.ne')).congr_deriv ?_
    rw [Real.rpow_sub ht, Real.rpow_one, hneg]
    field_simp
    linear_combination (-1 : ℝ) * hu

/-- Nil with `A = B`: the product `AC` is conserved. -/
theorem nil_invariant {A C : ℝ → ℝ} {t : ℝ} (hA : HasDerivAt A (C t / A t) t)
    (hC : HasDerivAt C (-C t ^ 2 / A t ^ 2) t) (h0 : A t ≠ 0) :
    HasDerivAt (fun s => A s * C s) 0 t :=
  (hA.mul hC).congr_deriv (by field_simp; ring)

/-- Nil: the volume grows, `d(ABC)/dt = C²` (the scalar curvature is negative). -/
theorem nil_volume (A B C : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    C / B * B * C + A * (C / A) * C + A * B * (-C ^ 2 / (A * B)) = C ^ 2 := by
  field_simp
  ring

/-- Sol in Milnor's frame: the product `AB` is conserved. -/
theorem sol_invariant {A B : ℝ → ℝ} {C t : ℝ}
    (hA : HasDerivAt A ((B t ^ 2 - A t ^ 2) / (B t * C)) t)
    (hB : HasDerivAt B ((A t ^ 2 - B t ^ 2) / (A t * C)) t)
    (h0 : A t ≠ 0) (h1 : B t ≠ 0) (h2 : C ≠ 0) :
    HasDerivAt (fun s => A s * B s) 0 t :=
  (hA.mul hB).congr_deriv (by field_simp; ring)

/-- A squashed sphere becomes round: along `A' = -8 + 4C/A`, `C' = -4C²/A²` the ratio `q = C/A`
obeys the logistic law `q' = 8q(1 - q)/A`. -/
theorem berger_ratio {A C : ℝ → ℝ} {t : ℝ} (hA : HasDerivAt A (-8 + 4 * C t / A t) t)
    (hC : HasDerivAt C (-4 * C t ^ 2 / A t ^ 2) t) (h0 : A t ≠ 0) :
    HasDerivAt (fun s => C s / A s) (8 * (C t / A t) * (1 - C t / A t) / A t) t :=
  (hC.div hA h0).congr_deriv (by field_simp; ring)

/-- … and `C²A/(A - C)` is conserved, so that `1 - C/A` is a constant times `C²`. -/
theorem berger_invariant {A C : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (-8 + 4 * C t / A t) t)
    (hC : HasDerivAt C (-4 * C t ^ 2 / A t ^ 2) t) (h0 : A t ≠ 0)
    (h1 : A t - C t ≠ 0) :
    HasDerivAt (fun s => C s ^ 2 * A s / (A s - C s)) 0 t :=
  (((hC.pow 2).mul hA).div (hA.sub hC) h1).congr_deriv
    (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]; field_simp; ring)

/-- The cover of `SL(2, ℝ)`: along `A' = 2 + C/A`, `C' = -C²/A²` the quantity `C²A/(A + C)` is
conserved. -/
theorem sl2_invariant {A C : ℝ → ℝ} {t : ℝ} (hA : HasDerivAt A (2 + C t / A t) t)
    (hC : HasDerivAt C (-C t ^ 2 / A t ^ 2) t) (h0 : A t ≠ 0) (h1 : A t + C t ≠ 0) :
    HasDerivAt (fun s => C s ^ 2 * A s / (A s + C s)) 0 t :=
  (((hC.pow 2).mul hA).div (hA.add hC) h1).congr_deriv
    (by simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; field_simp; ring)

/-- From `A = C = 1` the conserved value is `1/2`: `C² = (1 + C/A)/2`, so the fibre tends to
`1/√2` while the base grows. -/
theorem sl2_fibre (A C : ℝ) (h0 : A ≠ 0) (h1 : A + C ≠ 0) (h : C ^ 2 * A / (A + C) = 1 / 2) :
    C ^ 2 = (1 + C / A) / 2 := by
  rw [div_eq_iff h1] at h
  field_simp
  linear_combination 2 * h

/-! ## Surfaces -/

/-- On a closed surface `dA/dt = -2∫K dA = -4πχ` (Gauss–Bonnet), so the area is linear in time. -/
theorem area_law (A0 χ t : ℝ) :
    HasDerivAt (fun s : ℝ => A0 - 4 * Real.pi * χ * s) (-(4 * Real.pi * χ)) t :=
  (((hasDerivAt_id t).const_mul (4 * Real.pi * χ)).const_sub A0).congr_deriv (by ring)

/-- A sphere (`χ = 2`) of area `A₀` is gone at the time `A₀/(8π)`, whatever its shape. -/
theorem sphere_area_life (A0 : ℝ) : A0 - 4 * Real.pi * 2 * (A0 / (8 * Real.pi)) = 0 := by
  have := Real.pi_ne_zero
  field_simp
  ring

/-- Hamilton's cigar `(dx² + dy²)/(e + x² + y²)`, `e > 0`: its curvature is `2e/(e + x² + y²)`
(Liouville's formula `ForceCurvature.gaussCurvConformal`, with the partial derivatives written
out). For `e = 1` this is `2/(1 + r²)`. -/
theorem cigar_curvature (e x y : ℝ) (he : 0 < e) :
    ForceCurvature.gaussCurvConformal (1 / (e + x ^ 2 + y ^ 2))
      (-2 * x / (e + x ^ 2 + y ^ 2) ^ 2) (-2 * y / (e + x ^ 2 + y ^ 2) ^ 2)
      (-2 / (e + x ^ 2 + y ^ 2) ^ 2 + 8 * x ^ 2 / (e + x ^ 2 + y ^ 2) ^ 3)
      (-2 / (e + x ^ 2 + y ^ 2) ^ 2 + 8 * y ^ 2 / (e + x ^ 2 + y ^ 2) ^ 3)
      = 2 * e / (e + x ^ 2 + y ^ 2) := by
  have h : e + x ^ 2 + y ^ 2 ≠ 0 := by positivity
  unfold ForceCurvature.gaussCurvConformal
  field_simp
  ring

/-- The cigar moves by the Ricci flow `∂F/∂t = -2KF` of a surface: with `e = e^{4t}` the factor
`F = 1/(e^{4t} + x² + y²)` has the time derivative `-2 · 2e^{4t}/(e^{4t} + x² + y²) · F`. -/
theorem cigar_flow (x y t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 / (Real.exp (4 * s) + x ^ 2 + y ^ 2))
      (-2 * (2 * Real.exp (4 * t) / (Real.exp (4 * t) + x ^ 2 + y ^ 2))
        * (1 / (Real.exp (4 * t) + x ^ 2 + y ^ 2))) t := by
  have h : Real.exp (4 * t) + x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ => Real.exp (4 * s) + x ^ 2 + y ^ 2) (Real.exp (4 * t) * 4) t :=
    ((((hasDerivAt_id t).const_mul 4).exp.add_const (x ^ 2)).add_const (y ^ 2)).congr_deriv
      (by simp)
  exact ((hasDerivAt_const t (1 : ℝ)).div hd h).congr_deriv (by field_simp; ring)

/-- The same metric at the time `t` is the first one pulled back by the dilation by `e^{-2t}`:
the cigar is a steady soliton. -/
theorem cigar_steady (x y t : ℝ) :
    1 / (Real.exp (4 * t) + x ^ 2 + y ^ 2)
      = Real.exp (-2 * t) ^ 2 * (1 / (1 + (Real.exp (-2 * t) * x) ^ 2 + (Real.exp (-2 * t) * y) ^ 2)) := by
  have h1 : Real.exp (4 * t) * Real.exp (-2 * t) ^ 2 = 1 := by
    have e : 4 * t + (-2 * t + -2 * t) = 0 := by ring
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, e, Real.exp_zero]
  have hE : 0 < Real.exp (4 * t) := Real.exp_pos _
  have hd : 0 < Real.exp (-2 * t) := Real.exp_pos _
  generalize Real.exp (4 * t) = E at h1 hE ⊢
  generalize Real.exp (-2 * t) = d at h1 hd ⊢
  have h2 : E + x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h3 : 1 + (d * x) ^ 2 + (d * y) ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination (-1 : ℝ) * h1

/-- In polar form the cigar is `ds² + tanh²s dθ²` with `K = 2/cosh²s`, and the potential
`f = -2 ln cosh s` has `f' = -2 tanh s` and `f'' = -K`: the equation `Ric + Hess f = 0` of a steady
soliton along the meridian. -/
theorem cigar_potential (s : ℝ) :
    HasDerivAt (fun u : ℝ => -2 * Real.log (Real.cosh u)) (-2 * (Real.sinh s / Real.cosh s)) s ∧
    HasDerivAt (fun u : ℝ => -2 * (Real.sinh u / Real.cosh u)) (-(2 / Real.cosh s ^ 2)) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  refine ⟨((Real.hasDerivAt_cosh s).log hc).const_mul (-2), ?_⟩
  refine (((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc).const_mul (-2)).congr_deriv ?_
  field_simp
  linear_combination (-1 : ℝ) * Real.cosh_sq s

/-- … and around the axis, where `Hess f = φφ'f'` for the radius `φ = tanh s`. -/
theorem cigar_soliton_around (s : ℝ) :
    Real.sinh s / Real.cosh s * (1 / Real.cosh s ^ 2) * (-2 * (Real.sinh s / Real.cosh s))
      + 2 / Real.cosh s ^ 2 * (Real.sinh s / Real.cosh s) ^ 2 = 0 := by
  ring

/-- With `r = sinh s` the two forms of the curvature agree. -/
theorem cigar_polar (s : ℝ) : 2 / (1 + Real.sinh s ^ 2) = 2 / Real.cosh s ^ 2 := by
  rw [Real.cosh_sq]
  ring_nf

/-- The curvature of the cigar within the distance `S` of the tip: `∫ K dA` with `K = 2/cosh² s`
and the circle of the length `2π tanh s` is `2π (1 - 1/cosh² S) = 2π tanh² S`. It tends to `2π`,
half of the `4π` of a sphere: the cigar is a cap that closes a cylinder. -/
theorem cigar_cap (S : ℝ) :
    ∫ s in (0 : ℝ)..S,
        2 / Real.cosh s ^ 2 * (2 * Real.pi * (Real.sinh s / Real.cosh s))
      = 2 * Real.pi * (1 - 1 / Real.cosh S ^ 2) := by
  have hc : ∀ s : ℝ, Real.cosh s ≠ 0 := fun s => (Real.cosh_pos s).ne'
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => -(2 * Real.pi) / Real.cosh u ^ 2)
      (2 / Real.cosh s ^ 2 * (2 * Real.pi * (Real.sinh s / Real.cosh s))) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => Real.cosh u ^ 2) (2 * Real.cosh s * Real.sinh s) s := by
      simpa using (Real.hasDerivAt_cosh s).fun_pow 2
    have h2 := (hasDerivAt_const s (-(2 * Real.pi))).div h1 (pow_ne_zero 2 (hc s))
    refine h2.congr_deriv ?_
    have := hc s
    field_simp
    ring
  have hcont : Continuous fun s : ℝ =>
      2 / Real.cosh s ^ 2 * (2 * Real.pi * (Real.sinh s / Real.cosh s)) :=
    (continuous_const.div (Real.continuous_cosh.pow 2) (fun s => pow_ne_zero 2 (hc s))).mul
      (continuous_const.mul (Real.continuous_sinh.div Real.continuous_cosh hc))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hcont.intervalIntegrable 0 S)]
  simp only [Real.cosh_zero]
  ring

/-! ## Necks -/

/-- A neck of radius `r` between two bells of radius `R`: a cylinder is gone at `r²/2`, a round
sphere `S³` at `R²/4`; the neck goes first exactly when `r < R/√2`. -/
theorem neck_first (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    r ^ 2 / 2 < R ^ 2 / 4 ↔ r < R / Real.sqrt 2 := by
  have hs : 0 < R / Real.sqrt 2 := by positivity
  have h2 : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · intro h
    have h3 : r ^ 2 < (R / Real.sqrt 2) ^ 2 := by
      rw [h2]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hs.le h3
  · intro h
    have h3 : r ^ 2 < (R / Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ h hr.le (by norm_num)
    rw [h2] at h3
    linarith

/-! ## Entropy -/

/-- Perelman's entropy on the flat line for the density of the heat kernel: with `f = x²/(4τ)` the
integrand `τ f'² + f - 1` is `x²/(2τ) - 1`, the measure `(4πτ)^{-1/2} e^{-f} dx` is the Gaussian of
variance `2τ`, and the integral vanishes. -/
theorem gaussian_entropy_zero (τ : NNReal) (hτ : τ ≠ 0) :
    ∫ x, (x ^ 2 / (2 * (τ : ℝ)) - 1)
      ∂(ProbabilityTheory.gaussianReal 0 (2 * τ)) = 0 := by
  have hL : MeasureTheory.MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 0 (2 * τ)) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  have hv := ProbabilityTheory.variance_eq_sub hL
  rw [ProbabilityTheory.variance_fun_id_gaussianReal, ProbabilityTheory.integral_id_gaussianReal] at hv
  have hint : MeasureTheory.Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 (2 * τ)) :=
    hL.integrable_sq
  have hτ' : (τ : ℝ) ≠ 0 := by exact_mod_cast hτ
  rw [MeasureTheory.integral_sub (hint.div_const _) (MeasureTheory.integrable_const _),
    MeasureTheory.integral_div]
  simp only [Pi.pow_apply] at hv
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [← sub_eq_zero] at hv
  push_cast at hv
  field_simp
  linarith

/-- A Gaussian density of the variance `2σ` in dimension `n` has the entropy
`(n/2)(ρ - 1 - ln ρ)` with `ρ = τ/σ`: it is never negative. -/
theorem gaussian_entropy_nonneg (n ρ : ℝ) (hn : 0 ≤ n) (hρ : 0 < ρ) :
    0 ≤ n / 2 * (ρ - 1 - Real.log ρ) := by
  have h := Real.log_le_sub_one_of_pos hρ
  exact mul_nonneg (by positivity) (by linarith)

/-- A ball of radius `r ≥ π` in `S¹ × ℝ²` (the circle has the length `2π`), the shape of the cigar
times a line far from the tip: its volume is `2π²r² - 2π⁴/3`. -/
theorem thin_ball (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.pi * (r ^ 2 - θ ^ 2)
      = 2 * Real.pi ^ 2 * r ^ 2 - 2 * Real.pi ^ 4 / 3 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- Its ratio to `r³` is below `2π²/r`: no positive constant bounds it from below. -/
theorem thin_ball_ratio (r : ℝ) (hr : 0 < r) :
    (2 * Real.pi ^ 2 * r ^ 2 - 2 * Real.pi ^ 4 / 3) / r ^ 3
      < 2 * Real.pi ^ 2 / r := by
  rw [div_lt_div_iff₀ (by positivity) hr]
  nlinarith [mul_pos (pow_pos Real.pi_pos 4) hr]

end

end RicciFlow
