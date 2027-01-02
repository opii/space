/-
  The whole wing: span, spar and torsion box.

  The file of the lesson `wing_span_spar_torsion_box`.

  * **The lifting line.** A loading of the span is a sum of sines,
    `load A N θ = ∑ Aₙ sin (n+1)θ`. The sines are orthogonal on `[0, π]`
    (`sin_mul_sin_integral`), so the lift reads the first coefficient
    (`lift_sum`) and the induced drag is the sum of `(n+1) Aₙ²`
    (`drag_sum`): it is least when only the first term is there
    (`min_drag`, `min_drag_iff`). Glauert's integrals are fixed by a
    recurrence (`glauert_pointwise`, `glauert_regular`, `glauert_value`).
  * **The elliptic wing**: the slope of lift (`lift_slope`,
    `elliptic_slope`), the drag in terms of the span (`induced_drag_span`),
    the centroid of the loading at `4/(3π)` of the half span
    (`elliptic_centroid`), the tube of air (`momentum_picture`).
  * **The spar**: shear and moment of a uniform load, its deflection
    (`moment_uniform`, `deflection_uniform`, `tip_deflection`), the second
    moment of a rectangle and of two caps (`rect_second_moment`,
    `caps_stress`).
  * **The torsion box**: the torque of a shear flow does not depend on
    the point (`torque_origin_free`), it is twice the area
    (`rectangle_torque`), Bredt's twist from the energy (`bredt_energy`),
    the circle is the stiffest tube of a given perimeter
    (`isoperimetric_stiffness`, `circle_tube`), closed against slit
    (`closed_open`).
  * The numbers of the lesson between bounds.
-/
import Mathlib

open Real MeasureTheory intervalIntegral Finset

namespace WingStructure

/-! ## 1. Sines on `[0, π]` -/

/-- The integral of `cos kθ` over `[0, π]` vanishes for a whole `k ≠ 0`. -/
theorem integral_cos_int {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0:ℝ)..π, cos (k * θ) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have h : ∀ x ∈ Set.uIcc (0:ℝ) π,
      HasDerivAt (fun θ : ℝ => sin (k * θ) / k) (cos (k * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun θ : ℝ => (k:ℝ) * θ) (k:ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k:ℝ)
    have h2 := (h1.sin).div_const (k:ℝ)
    convert h2 using 1
    field_simp
  have hc : Continuous fun θ : ℝ => cos (k * θ) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp [Real.sin_int_mul_pi]

/-- **The sines are orthogonal on `[0, π]`.** -/
theorem sin_mul_sin_integral {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ θ in (0:ℝ)..π, sin (n * θ) * sin (m * θ) = if n = m then π / 2 else 0 := by
  have key : ∀ θ : ℝ, sin (n * θ) * sin (m * θ)
      = (cos ((((n:ℤ) - m : ℤ) : ℝ) * θ) - cos ((((n:ℤ) + m : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [key]
  have c1 : Continuous fun θ : ℝ => cos ((((n:ℤ) - m : ℤ) : ℝ) * θ) := by fun_prop
  have c2 : Continuous fun θ : ℝ => cos ((((n:ℤ) + m : ℤ) : ℝ) * θ) := by fun_prop
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have hs : ((n:ℤ) + m : ℤ) ≠ 0 := by omega
  rw [integral_cos_int hs]
  by_cases h : n = m
  · subst h
    simp
  · have hd : ((n:ℤ) - m : ℤ) ≠ 0 := by omega
    rw [integral_cos_int hd]
    simp [h]

/-- A loading of the span: a finite sum of sines. -/
noncomputable def load (A : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ n ∈ range N, A n * sin ((n + 1 : ℕ) * θ)

/-- The downwash it makes, multiplied by `sin θ`. -/
noncomputable def wash (A : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ n ∈ range N, (n + 1 : ℕ) * A n * sin ((n + 1 : ℕ) * θ)

private theorem integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b) ∧
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    simp only [sum_insert hi]
    exact ⟨hi'.add h1, by rw [intervalIntegral.integral_add hi' h1, h2]⟩

private theorem sin_sin_int (n m : ℕ) :
    IntervalIntegrable (fun θ : ℝ => sin ((n + 1 : ℕ) * θ) * sin ((m + 1 : ℕ) * θ))
      volume 0 π :=
  (by fun_prop : Continuous fun θ : ℝ =>
    sin ((n + 1 : ℕ) * θ) * sin ((m + 1 : ℕ) * θ)).intervalIntegrable _ _

/-- **The lift reads the first coefficient.** -/
theorem lift_sum (A : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∫ θ in (0:ℝ)..π, load A N θ * sin θ = π / 2 * A 0 := by
  have e : ∀ θ : ℝ, load A N θ * sin θ
      = ∑ n ∈ range N, A n * (sin ((n + 1 : ℕ) * θ) * sin ((0 + 1 : ℕ) * θ)) := by
    intro θ
    simp only [load, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    simp
    ring
  simp_rw [e]
  rw [(integral_sum _ _ _ _ (fun n _ => (sin_sin_int n 0).const_mul (A n))).2]
  simp_rw [intervalIntegral.integral_const_mul,
    sin_mul_sin_integral (Nat.succ_pos _) (Nat.succ_pos 0)]
  rw [sum_eq_single 0]
  · simp
    ring
  · intro n _ hn
    simp [hn]
  · intro h
    exact absurd (mem_range.mpr hN) h

/-- **The induced drag is a sum of squares.** -/
theorem drag_sum (A : ℕ → ℝ) (N : ℕ) :
    ∫ θ in (0:ℝ)..π, load A N θ * wash A N θ
      = π / 2 * ∑ n ∈ range N, (n + 1 : ℕ) * A n ^ 2 := by
  have e : ∀ θ : ℝ, load A N θ * wash A N θ
      = ∑ n ∈ range N, ∑ m ∈ range N, A n * ((m + 1 : ℕ) * A m)
          * (sin ((n + 1 : ℕ) * θ) * sin ((m + 1 : ℕ) * θ)) := by
    intro θ
    simp only [load, wash, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    ring
  simp_rw [e]
  rw [(integral_sum _ _ _ _ (fun n _ =>
    (integral_sum _ _ _ _ (fun m _ => (sin_sin_int n m).const_mul _)).1)).2]
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [(integral_sum _ _ _ _ (fun m _ => (sin_sin_int n m).const_mul _)).2]
  simp_rw [intervalIntegral.integral_const_mul,
    sin_mul_sin_integral (Nat.succ_pos _) (Nat.succ_pos _)]
  rw [sum_eq_single n]
  · simp
    ring
  · intro m _ hm
    have : ¬ (n = m) := fun h => hm h.symm
    simp [this]
  · intro h
    exact absurd hn h

/-- **Least induced drag.** For a given first coefficient (a given lift) the sum is least
when there is nothing else. -/
theorem min_drag (A : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    A 0 ^ 2 ≤ ∑ n ∈ range N, (n + 1 : ℕ) * A n ^ 2 := by
  have h0 : (0:ℕ) ∈ range N := mem_range.mpr hN
  have := single_le_sum (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ) * A n ^ 2)
    (fun n _ => by positivity) h0
  simpa using this

/-- Equality holds exactly for the loading with one term: the ellipse. -/
theorem min_drag_iff (A : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ n ∈ range N, (n + 1 : ℕ) * A n ^ 2 = A 0 ^ 2 ↔ ∀ n ∈ range N, n ≠ 0 → A n = 0 := by
  have h0 : (0:ℕ) ∈ range N := mem_range.mpr hN
  rw [← add_sum_erase _ _ h0]
  have hnn : ∀ n ∈ (range N).erase 0, 0 ≤ ((n + 1 : ℕ) : ℝ) * A n ^ 2 :=
    fun n _ => by positivity
  constructor
  · intro h n hn hne
    have hz : ∑ n ∈ (range N).erase 0, ((n + 1 : ℕ) : ℝ) * A n ^ 2 = 0 := by
      simp at h
      simpa using h
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hz n (mem_erase.mpr ⟨hne, hn⟩)
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : A n ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpos.ne'
      · exact h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  · intro h
    have hz : ∑ n ∈ (range N).erase 0, ((n + 1 : ℕ) : ℝ) * A n ^ 2 = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have := h n (mem_of_mem_erase hn) (ne_of_mem_erase hn)
      simp [this]
    rw [hz]
    simp

/-! ## 2. Glauert's integrals -/

/-- The identity behind the recurrence of Glauert's integrals. -/
theorem glauert_pointwise (n θ θ₀ : ℝ) :
    cos ((n + 1) * θ) + cos ((n - 1) * θ) - 2 * cos θ₀ * cos (n * θ)
      = 2 * cos (n * θ) * (cos θ - cos θ₀) := by
  rw [add_mul, sub_mul, one_mul, cos_add, cos_sub]
  ring

/-- The regular integral that is left: zero. -/
theorem glauert_regular (n : ℕ) :
    ∫ θ in (0:ℝ)..π, 2 * cos ((n + 1 : ℕ) * θ) = 0 := by
  rw [intervalIntegral.integral_const_mul]
  have := integral_cos_int (k := ((n + 1 : ℕ) : ℤ)) (by omega)
  simp only [Int.cast_natCast] at this
  rw [this, mul_zero]

/-- The same recurrence for the sines. -/
theorem sin_recurrence (n t : ℝ) :
    sin ((n + 1) * t) + sin ((n - 1) * t) = 2 * cos t * sin (n * t) := by
  rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
  ring

/-- **Glauert's integrals.** A sequence with `J₀ = 0`, `J₁ = π` and the recurrence
`Jₙ₊₂ + Jₙ = 2 cos θ₀ Jₙ₊₁` is `π sin nθ₀ / sin θ₀`. -/
theorem glauert_value {J : ℕ → ℝ} {θ₀ : ℝ} (hs : sin θ₀ ≠ 0) (h0 : J 0 = 0) (h1 : J 1 = π)
    (hrec : ∀ n, J (n + 2) + J n = 2 * cos θ₀ * J (n + 1)) (n : ℕ) :
    J n = π * sin (n * θ₀) / sin θ₀ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]; field_simp
  | more n ih0 ih1 =>
    have hr := hrec n
    have hsr := sin_recurrence ((n:ℝ) + 1) θ₀
    have e1 : ((n:ℝ) + 1 + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((n:ℝ) + 1 - 1) = (n : ℝ) := by ring
    have e3 : ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, e3] at hsr
    have : J (n + 2) = 2 * cos θ₀ * J (n + 1) - J n := by linarith
    have hs2 : sin (((n + 2 : ℕ) : ℝ) * θ₀)
        = 2 * cos θ₀ * sin (((n + 1 : ℕ) : ℝ) * θ₀) - sin ((n:ℝ) * θ₀) := by linarith
    rw [this, ih0, ih1, hs2]
    ring

/-! ## 3. The elliptic wing -/

/-- **The slope of lift of a finite wing.** The section sees the angle less the induced
angle `C / (π λ)`. -/
theorem lift_slope {a₀ lam α C : ℝ} (ha : 0 < a₀) (hl : 0 < lam) :
    C = a₀ * (α - C / (π * lam)) ↔ C = a₀ * α / (1 + a₀ / (π * lam)) := by
  have hp := pi_pos
  have h1 : (1 + a₀ / (π * lam)) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- With the slope `2π` of a thin section. -/
theorem elliptic_slope {lam : ℝ} (hl : 0 < lam) (α : ℝ) :
    2 * π * α / (1 + 2 * π / (π * lam)) = 2 * π * α * lam / (lam + 2) := by
  have hp := pi_pos
  field_simp

/-- **The induced drag knows the span, not the area.** -/
theorem induced_drag_span {q S b L : ℝ} (hq : q ≠ 0) (hS : S ≠ 0) (hb : b ≠ 0) :
    q * S * ((L / (q * S)) ^ 2 / (π * (b ^ 2 / S))) = L ^ 2 / (q * π * b ^ 2) := by
  have hp := pi_ne_zero
  field_simp

/-- The moment of the elliptic loading. -/
theorem integral_sin_cos_sq : ∫ t in (0:ℝ)..(π / 2), sin t * cos t ^ 2 = 1 / 3 := by
  have h : ∀ x ∈ Set.uIcc (0:ℝ) (π / 2),
      HasDerivAt (fun t : ℝ => -(cos t ^ 3) / 3) (sin x * cos x ^ 2) x := by
    intro x _
    have := (((hasDerivAt_cos x).pow 3).neg).div_const 3
    convert this using 1
    ring
  have hc : Continuous fun t : ℝ => sin t * cos t ^ 2 := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp
  norm_num

/-- The sum of the elliptic loading. -/
theorem integral_cos_sq_quarter : ∫ t in (0:ℝ)..(π / 2), cos t ^ 2 = π / 4 := by
  rw [integral_cos_sq]
  simp
  ring

/-- **The elliptic loading acts at `4/(3π)` of the half span.** -/
theorem elliptic_centroid {s : ℝ} (hs : 0 < s) :
    (s ^ 2 * ∫ t in (0:ℝ)..(π / 2), sin t * cos t ^ 2)
        / (s * ∫ t in (0:ℝ)..(π / 2), cos t ^ 2)
      = 4 / (3 * π) * s := by
  rw [integral_sin_cos_sq, integral_cos_sq_quarter]
  have hp := pi_pos
  field_simp

/-- **A tube of air.** The lift of the elliptic wing is the momentum given to the air that
passes through the circle on the span, with the downward speed `2w`, `w = Γ₀/(2b)`. -/
theorem momentum_picture {b : ℝ} (hb : b ≠ 0) (ρ U Γ₀ : ℝ) :
    ρ * U * (π * b ^ 2 / 4) * (2 * (Γ₀ / (2 * b))) = ρ * U * Γ₀ * (π * b / 4) := by
  field_simp

/-! ## 4. The spar -/

/-- Moment and shear of a uniform load on a beam held at `0` and free at `s`. -/
theorem moment_uniform (q s y : ℝ) :
    HasDerivAt (fun y : ℝ => q * (s - y) ^ 2 / 2) (-(q * (s - y))) y := by
  have := ((((hasDerivAt_id' y).const_sub s).pow 2).const_mul q).div_const 2
  convert this using 1
  simp
  ring

/-- The deflection of that beam: its second derivative is the moment over `EI`, and it
leaves the root with no displacement and no slope. -/
theorem deflection_uniform {EI : ℝ} (hE : EI ≠ 0) (q s y : ℝ) :
    HasDerivAt (fun y : ℝ => q * (y ^ 4 - 4 * s * y ^ 3 + 6 * s ^ 2 * y ^ 2) / (24 * EI))
        (q * (4 * y ^ 3 - 12 * s * y ^ 2 + 12 * s ^ 2 * y) / (24 * EI)) y ∧
    HasDerivAt (fun y : ℝ => q * (4 * y ^ 3 - 12 * s * y ^ 2 + 12 * s ^ 2 * y) / (24 * EI))
        (q * (s - y) ^ 2 / 2 / EI) y := by
  constructor
  · have := (((((hasDerivAt_pow 4 y).sub ((hasDerivAt_pow 3 y).const_mul (4 * s))).add
      ((hasDerivAt_pow 2 y).const_mul (6 * s ^ 2))).const_mul q).div_const (24 * EI))
    convert this using 1
    norm_num
    ring
  · have := (((((hasDerivAt_pow 3 y).const_mul 4).sub
      ((hasDerivAt_pow 2 y).const_mul (12 * s))).add
      ((hasDerivAt_id y).const_mul (12 * s ^ 2))).const_mul q).div_const (24 * EI)
    convert this using 1
    norm_num
    field_simp
    ring

/-- The deflection of the tip. -/
theorem tip_deflection {EI : ℝ} (hE : EI ≠ 0) (q s : ℝ) :
    q * (s ^ 4 - 4 * s * s ^ 3 + 6 * s ^ 2 * s ^ 2) / (24 * EI) = q * s ^ 4 / (8 * EI) := by
  field_simp
  ring

/-- The second moment of a rectangle about its middle line: the same integral as for the
waterplane of a pontoon. -/
theorem rect_second_moment (b h : ℝ) :
    ∫ z in (-(h / 2))..(h / 2), b * z ^ 2 = b * h ^ 3 / 12 := by
  have hd : ∀ x ∈ Set.uIcc (-(h / 2)) (h / 2),
      HasDerivAt (fun z : ℝ => b * z ^ 3 / 3) (b * x ^ 2) x := by
    intro x _
    have := ((hasDerivAt_pow 3 x).const_mul b).div_const 3
    convert this using 1
    norm_num
    ring
  have hc : Continuous fun z : ℝ => b * z ^ 2 := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- Two caps of area `A` at the distance `h`: the stress is the moment over `A h`. -/
theorem caps_stress {A h : ℝ} (hA : A ≠ 0) (hh : h ≠ 0) (M : ℝ) :
    M * (h / 2) / (2 * A * (h / 2) ^ 2) = M / (A * h) := by
  field_simp

/-- Curvature from the stress: `κ = σ / (E h/2)`. -/
theorem curvature_from_stress {A h E : ℝ} (hA : A ≠ 0) (hh : h ≠ 0) (hE : E ≠ 0) (M : ℝ) :
    M / (E * (2 * A * (h / 2) ^ 2)) = M / (A * h) / (E * (h / 2)) := by
  field_simp

/-! ## 5. The torsion box -/

/-- **The torque of a closed shear flow does not depend on the point.** For a closed
polygon the sum of the moments of its sides about `o` is the same for every `o`. -/
theorem torque_origin_free (x y : ℕ → ℝ) (n : ℕ) (hx : x n = x 0) (hy : y n = y 0)
    (ox oy : ℝ) :
    ∑ i ∈ range n, ((x i - ox) * (y (i + 1) - y i) - (y i - oy) * (x (i + 1) - x i))
      = ∑ i ∈ range n, (x i * (y (i + 1) - y i) - y i * (x (i + 1) - x i)) := by
  have h1 : ∑ i ∈ range n, (y (i + 1) - y i) = 0 := by
    rw [Finset.sum_range_sub]; linarith
  have h2 : ∑ i ∈ range n, (x (i + 1) - x i) = 0 := by
    rw [Finset.sum_range_sub]; linarith
  have : ∀ i, ((x i - ox) * (y (i + 1) - y i) - (y i - oy) * (x (i + 1) - x i))
      = (x i * (y (i + 1) - y i) - y i * (x (i + 1) - x i))
        - ox * (y (i + 1) - y i) + oy * (x (i + 1) - x i) := fun i => by ring
  simp_rw [this]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2]
  ring

/-- For a box `a × b` the sum is twice the area: `T = 2 A q`. -/
theorem rectangle_torque (a b : ℝ) :
    (0 * (0 - 0) - 0 * (a - 0)) + (a * (b - 0) - 0 * (a - a))
      + (a * (b - b) - b * (0 - a)) + (0 * (0 - b) - b * (0 - 0)) = 2 * (a * b) := by
  ring

/-- **Bredt's second formula from the energy.** The work of the torque on the twist is the
energy of shear in the wall; with `q = T / (2A)` this gives the twist. -/
theorem bredt_energy {A G t T P θ' : ℝ} (hA : A ≠ 0) (hG : G ≠ 0) (ht : t ≠ 0) (hT : T ≠ 0)
    (h : T * θ' / 2 = (T / (2 * A) / t) ^ 2 / (2 * G) * (t * P)) :
    θ' = T * P / (4 * A ^ 2 * G * t) := by
  field_simp at h ⊢
  linear_combination h

/-- **The circle is the stiffest tube.** With the isoperimetric inequality `4πA ≤ P²`, the
torsion constant `4A²t/P` of a closed tube of perimeter `P` is at most `P³t/(4π²)`. -/
theorem isoperimetric_stiffness {A P t : ℝ} (hA : 0 ≤ A) (hP : 0 < P) (ht : 0 ≤ t)
    (iso : 4 * π * A ≤ P ^ 2) :
    4 * A ^ 2 * t / P ≤ P ^ 3 * t / (4 * π ^ 2) := by
  have hp := pi_pos
  rw [div_le_div_iff₀ hP (by positivity)]
  have h1 : (4 * π * A) ^ 2 ≤ (P ^ 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) iso
  nlinarith [mul_le_mul_of_nonneg_right h1 ht]

/-- For the circle the bound is reached: `J = 2πR³t`. -/
theorem circle_tube {R : ℝ} (hR : 0 < R) (t : ℝ) :
    4 * (π * R ^ 2) ^ 2 * t / (2 * π * R) = 2 * π * R ^ 3 * t ∧
    (2 * π * R) ^ 3 * t / (4 * π ^ 2) = 2 * π * R ^ 3 * t := by
  have hp := pi_pos
  constructor <;> field_simp <;> ring

/-- **Closed against slit.** A closed round tube is `3R²/t²` times as stiff in torsion as
the same tube cut along its length. -/
theorem closed_open {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    2 * π * R ^ 3 * t / (2 * π * R * t ^ 3 / 3) = 3 * R ^ 2 / t ^ 2 := by
  have hp := pi_pos
  field_simp

/-- A square box against a round tube of the same perimeter and wall. -/
theorem square_against_circle {a : ℝ} (ha : 0 < a) (t : ℝ) :
    4 * (a ^ 2) ^ 2 * t / (4 * a) = a ^ 3 * t ∧
    (4 * a) ^ 3 * t / (4 * π ^ 2) = 16 / π ^ 2 * (a ^ 3 * t) := by
  have hp := pi_pos
  constructor
  · field_simp
  · field_simp
    ring

/-! ## 6. The numbers of the lesson -/

/-- Induced drag at `C_L = 0.5` for the aspect ratios 8 and 25. -/
theorem drag_example :
    0.00994 < (0.5:ℝ) ^ 2 / (π * 8) ∧ (0.5:ℝ) ^ 2 / (π * 8) < 0.00995 ∧
    0.00318 < (0.5:ℝ) ^ 2 / (π * 25) ∧ (0.5:ℝ) ^ 2 / (π * 25) < 0.00319 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hp := pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- The slopes of lift for the aspect ratios 8 and 25. -/
theorem slope_example :
    5.026 < 2 * π * 8 / (8 + 2) ∧ 2 * π * 8 / (8 + 2) < 5.027 ∧
    5.817 < 2 * π * 25 / (25 + 2) ∧ 2 * π * 25 / (25 + 2) < 5.819 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The centroid of the elliptic loading: `4/(3π)` is about `0.4244`. -/
theorem centroid_example : 0.4244 < 4 / (3 * π) ∧ 4 / (3 * π) < 0.4245 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hp := pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- A square box has `π²/16`, about 62 %, of the stiffness of the round tube. -/
theorem square_example : 0.616 < π ^ 2 / 16 ∧ π ^ 2 / 16 < 0.617 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor <;> nlinarith

/-- The box of the example: `0.6 m × 0.18 m`, wall `1.5 mm`, against the same wall slit. -/
theorem box_example :
    4 * ((0.6:ℝ) * 0.18) ^ 2 * 0.0015 / 1.56 / (1.56 * 0.0015 ^ 3 / 3) > 25000 ∧
    (3:ℝ) * 50 ^ 2 / 1 ^ 2 = 7500 := by
  constructor <;> norm_num

end WingStructure
