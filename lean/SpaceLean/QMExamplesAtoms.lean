import Mathlib
import SpaceLean.QMPerturbation

/-!
# Quantum mechanics by examples: atoms, molecules and many bodies
(lesson `qm_examples_atoms_many_body`)

Ten computed examples to book chapters 10–14 and 20 of Gustafson & Sigal. For every example Lean
checks the algebraic identity or the inequality behind it, and the number as a two-sided bound
with rational constants. The constants of nature are CODATA 2022; measured values (ionization
energies, the affinity of hydrogen, the lifetime of the `2p` state, the constants of the molecule
HCl, the densities) are inputs, cited in the lesson.

* **Two electrons (§2).** The radial integrals of two orbitals `e^{-pr}`, `e^{-qr}`
  (`slater_integrals`, `orbital_gradient`), the potential of a spherical cloud by Newton's theorem
  (`cloud_potential`) and the repulsion of two clouds (`repulsion_integral`); the Rayleigh quotient
  of the function `e^{-a r₁ - b r₂} + e^{-b r₁ - a r₂}` in closed form (`twoExp`,
  `twoExp_rayleigh`), its diagonal `ζ² - 2Zζ + 5ζ/8` (`twoExp_diag`) with the minimum
  `-(Z - 5/16)²` (`one_exponent_min`); helium (`helium_ladder`, `helium_numbers`) and the negative
  hydrogen ion, whose two-exponent energy lies below the threshold `-1/2`
  (`hydride_two_exponents`, `hydride_binding`).
* **An atom in a field (§3).** The Bohr magneton in gigahertz and in kelvin per tesla
  (`zeeman_units`), the splitting of a line in wavelength (`zeeman_wavelength`,
  `zeeman_wavelength_number`), the field at which the quadratic term equals the linear one
  (`critical_field`, `critical_field_number`); the Stark effect of the level `n = 2`: the matrix
  element `-3` (`stark_radial`, `stark_angular`), the four eigenvectors (`stark_levels`), the
  number (`stark_numbers`); the polarizability `9/2` of the ground state from the first-order
  function `(r + r²/2) e^{-r} cos θ` (`dalgarno_lewis`, `polarizability`); width and lifetime
  (`width_lifetime`, `lorentzian_half_width`) and the Lyman limit (`lyman_limit`).
* **A molecule and a slow field (§4).** The reduced mass, the bond length, the small parameter
  and the two quanta of HCl (`hcl_reduced_mass`, `hcl_bond`, `hcl_epsilon`, `hcl_quanta`,
  `hcl_rotation_scale`), the isotope DCl (`isotope_dcl`); the phase of a spin on a cone
  (`cone_phase`), the field in the rotating frame (`effective_field`) and the exact error of the
  adiabatic phase (`nonadiabatic_bound`, `lap_phase`, `neutron_numbers`).
* **Many bosons (§5).** The critical temperature (`boseTc`, `tc_scaling`, `helium_tc`,
  `rubidium_tc`), the thermal wavelength at the transition (`thermal_wavelength_ratio`), the
  condensed fraction at half the critical temperature (`condensed_half`); the uniform state of
  the Gross–Pitaevskii equation: pressure and sound (`gp_pressure_sound`), the healing length
  (`gp_lengths`), the numbers (`gp_numbers`) and the ratio to the critical temperature
  (`gp_over_tc`, `gp_over_tc_number`).
* **Many fermions (§6).** The count of states and the mean energy (`fermi_count`,
  `fermi_mean_energy`), the Fermi energy in two forms (`fermiEnergy`, `fermi_energy_form`) and
  copper (`copper_density`, `copper_fermi_energy`, `copper_fermi_scales`).

Not here, because Mathlib has no unbounded self-adjoint operators with their essential spectrum:
the HVZ theorem, the variational principle for the helium operator, the theorem on perturbation
of an isolated eigenvalue, the adiabatic theorem, the theorem of Lieb and Seiringer. The value
`ζ(3/2) = 2.612375` is an input.
-/

namespace QMExamplesAtoms

open Real MeasureTheory Filter Topology Matrix

/-! ## Constants (SI, CODATA 2022) -/

/-- Planck's constant, J s (exact). -/
noncomputable def planck : ℝ := 6.62607015e-34

/-- The elementary charge, C (exact). -/
noncomputable def charge : ℝ := 1.602176634e-19

/-- The speed of light, m/s (exact). -/
noncomputable def light : ℝ := 299792458

/-- Boltzmann's constant, J/K (exact). -/
noncomputable def boltzmann : ℝ := 1.380649e-23

/-- The mass of the electron, kg. -/
noncomputable def emass : ℝ := 9.1093837139e-31

/-- The atomic mass unit, kg. -/
noncomputable def amu : ℝ := 1.66053906892e-27

/-- The Bohr radius, m. -/
noncomputable def bohr : ℝ := 5.29177210544e-11

/-- The hartree, eV. -/
noncomputable def hartree : ℝ := 27.211386246

/-- The Bohr magneton, eV/T. -/
noncomputable def magneton : ℝ := 5.7883817982e-5

/-- A root by its power: bounds of `A x^{2/3}` from bounds of `A³ x²`, when `A` and `x` are known
between two nonnegative numbers. -/
theorem root_bounds {A Alo Ahi x xlo xhi lo hi : ℝ} (hAlo : 0 ≤ Alo) (hA1 : Alo ≤ A)
    (hA2 : A ≤ Ahi) (hxlo : 0 ≤ xlo) (hx1 : xlo ≤ x) (hx2 : x ≤ xhi) (hhi : 0 ≤ hi)
    (h1 : lo ^ 3 < Alo ^ 3 * xlo ^ 2) (h2 : Ahi ^ 3 * xhi ^ 2 < hi ^ 3) :
    lo < A * x ^ (2 / 3 : ℝ) ∧ A * x ^ (2 / 3 : ℝ) < hi := by
  have hA : 0 ≤ A := hAlo.trans hA1
  have hx : 0 ≤ x := hxlo.trans hx1
  have hc : (A * x ^ (2 / 3 : ℝ)) ^ 3 = A ^ 3 * x ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
    have e : (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  have hy : 0 ≤ A * x ^ (2 / 3 : ℝ) := mul_nonneg hA (Real.rpow_nonneg hx _)
  have l1 : Alo ^ 3 * xlo ^ 2 ≤ A ^ 3 * x ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hAlo hA1 3) (pow_le_pow_left₀ hxlo hx1 2) (pow_nonneg hxlo 2)
      (pow_nonneg hA 3)
  have l2 : A ^ 3 * x ^ 2 ≤ Ahi ^ 3 * xhi ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hA hA2 3) (pow_le_pow_left₀ hx hx2 2) (pow_nonneg hx 2)
      (pow_nonneg (hA.trans hA2) 3)
  constructor
  · apply lt_of_pow_lt_pow_left₀ 3 hy
    rw [hc]
    exact lt_of_lt_of_le h1 l1
  · apply lt_of_pow_lt_pow_left₀ 3 hhi
    rw [hc]
    exact lt_of_le_of_lt l2 h2

/-! ## §2: two electrons (helium and the negative hydrogen ion) -/

/-- §2.B. The radial derivative of the orbital `e^{-pr}` is `-p e^{-pr}`, and the product of two
such derivatives is `pq e^{-(p+q)r}`: the kinetic integral of two orbitals is `pq/2` times their
overlap. -/
theorem orbital_gradient (p q r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-(p * r))) (-p * Real.exp (-(p * r))) r
      ∧ (-p * Real.exp (-(p * r))) * (-q * Real.exp (-(q * r)))
          = p * q * Real.exp (-((p + q) * r)) := by
  constructor
  · have h : HasDerivAt (fun r : ℝ => -(p * r)) (-p) r :=
      (((hasDerivAt_id' r).const_mul p).fun_neg).congr_deriv (by ring)
    exact h.exp.congr_deriv (by ring)
  · have h : Real.exp (-((p + q) * r)) = Real.exp (-(p * r)) * Real.exp (-(q * r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h]
    ring

/-- §2.B. The radial integrals of two orbitals `e^{-pr}`, `e^{-qr}` (the factor `4π` of the
angles is left out): the overlap `∫ r² e^{-(p+q)r} dr = 2/(p+q)³` and the attraction to the
nucleus `∫ r e^{-(p+q)r} dr = 1/(p+q)²`. -/
theorem slater_integrals (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-((p + q) * r)) = 2 / (p + q) ^ 3)
      ∧ (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-((p + q) * r)) = 1 / (p + q) ^ 2) := by
  have hpq : 0 < p + q := add_pos hp hq
  constructor
  · rw [QMPerturbation.exp_moment 2 (p + q) hpq]
    norm_num [Nat.factorial]
  · have h := QMPerturbation.exp_moment 1 (p + q) hpq
    simp only [pow_one] at h
    rw [h]
    norm_num [Nat.factorial]

/-- §2.B, Newton's theorem (`QMPerturbation.newton_shell`) for the cloud of density `e^{-2qs}`:
the charge inside the radius `r` acts from the centre and every shell outside adds its constant,
`Φ(r) = (4π/r) ∫₀^r s² e^{-2qs} ds + 4π ∫_r^∞ s e^{-2qs} ds = (π/(q³r)) (1 - (1 + qr) e^{-2qr})`. -/
theorem cloud_potential (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    4 * π / r * (∫ s in (0 : ℝ)..r, s ^ 2 * Real.exp (-(2 * q * s)))
        + 4 * π * (∫ s in Set.Ioi r, s * Real.exp (-(2 * q * s)))
      = π / (q ^ 3 * r) * (1 - (1 + q * r) * Real.exp (-(2 * q * r))) := by
  have hexp : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(2 * q * s)))
      (-(2 * q) * Real.exp (-(2 * q * s))) s := fun s => by
    have h : HasDerivAt (fun s : ℝ => -(2 * q * s)) (-(2 * q)) s :=
      (((hasDerivAt_id' s).const_mul (2 * q)).fun_neg).congr_deriv (by ring)
    exact h.exp.congr_deriv (by ring)
  have hsq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := fun s => by
    simpa using hasDerivAt_pow 2 s
  -- the charge inside
  have h1 : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => -(s ^ 2 / (2 * q) + s / (2 * q ^ 2) + 1 / (4 * q ^ 3))
        * Real.exp (-(2 * q * s))) (s ^ 2 * Real.exp (-(2 * q * s))) s := by
    intro s
    have hp : HasDerivAt (fun s : ℝ => -(s ^ 2 / (2 * q) + s / (2 * q ^ 2) + 1 / (4 * q ^ 3)))
        (-(2 * s / (2 * q) + 1 / (2 * q ^ 2))) s :=
      ((((hsq s).div_const (2 * q)).add ((hasDerivAt_id' s).div_const (2 * q ^ 2))).add_const
        (1 / (4 * q ^ 3))).neg
    refine (hp.mul (hexp s)).congr_deriv ?_
    field_simp
    ring
  have i1 : ∫ s in (0 : ℝ)..r, s ^ 2 * Real.exp (-(2 * q * s))
      = 1 / (4 * q ^ 3) - (r ^ 2 / (2 * q) + r / (2 * q ^ 2) + 1 / (4 * q ^ 3))
          * Real.exp (-(2 * q * r)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      ((by fun_prop : Continuous fun s : ℝ => s ^ 2 * Real.exp (-(2 * q * s))).intervalIntegrable
        _ _)]
    simp
    ring
  -- the shells outside
  have h2 : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => -(s / (2 * q) + 1 / (4 * q ^ 2)) * Real.exp (-(2 * q * s)))
      (s * Real.exp (-(2 * q * s))) s := by
    intro s
    have hp : HasDerivAt (fun s : ℝ => -(s / (2 * q) + 1 / (4 * q ^ 2))) (-(1 / (2 * q))) s :=
      (((hasDerivAt_id' s).div_const (2 * q)).add_const (1 / (4 * q ^ 2))).neg
    refine (hp.mul (hexp s)).congr_deriv ?_
    field_simp
    ring
  have hu : Tendsto (fun s : ℝ => 2 * q * s) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have t1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  have t0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hu
  have hlim : Tendsto (fun s : ℝ => -(s / (2 * q) + 1 / (4 * q ^ 2)) * Real.exp (-(2 * q * s)))
      atTop (𝓝 0) := by
    have h := (t1.const_mul (-(1 / (4 * q ^ 2)))).sub (t0.const_mul (1 / (4 * q ^ 2)))
    simp only [mul_zero, sub_zero] at h
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
    field_simp
    ring
  have i2 : ∫ s in Set.Ioi r, s * Real.exp (-(2 * q * s))
      = (r / (2 * q) + 1 / (4 * q ^ 2)) * Real.exp (-(2 * q * r)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => h2 s)
      (fun s hs => mul_nonneg (hr.le.trans (le_of_lt hs)) (Real.exp_pos _).le) hlim]
    ring
  rw [i1, i2]
  field_simp
  ring

/-- The overlap of two orbitals `e^{-pr}`, `e^{-qr}`. -/
noncomputable def ovl (p q : ℝ) : ℝ := 8 * π / (p + q) ^ 3

/-- Their kinetic integral: `pq/2` times the overlap (`orbital_gradient`). -/
noncomputable def kin (p q : ℝ) : ℝ := p * q / 2 * ovl p q

/-- Their integral with `1/r`. -/
noncomputable def att (p q : ℝ) : ℝ := 4 * π / (p + q) ^ 2

/-- The repulsion of the clouds `e^{-2pr}` and `e^{-2qr}`. -/
noncomputable def rep (p q : ℝ) : ℝ :=
  π ^ 2 * (p ^ 2 + 3 * p * q + q ^ 2) / (p ^ 2 * q ^ 2 * (p + q) ^ 3)

/-- §2.B. The repulsion integral: the potential of the cloud `e^{-2qr}` (`cloud_potential`)
integrated against the cloud `e^{-2pr}` leaves three moments, and
`4π (π/q³) (∫ r e^{-2pr} - ∫ r e^{-2(p+q)r} - q ∫ r² e^{-2(p+q)r})` is
`π² (p² + 3pq + q²)/(p² q² (p+q)³)`. -/
theorem repulsion_integral (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    4 * π * (π / q ^ 3) * ((∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(2 * p * r)))
        - (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(2 * (p + q) * r)))
        - q * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(2 * (p + q) * r))))
      = rep p q := by
  have hpq : 0 < p + q := add_pos hp hq
  have h1 := QMPerturbation.exp_moment 1 (2 * p) (by positivity)
  have h2 := QMPerturbation.exp_moment 1 (2 * (p + q)) (by positivity)
  have h3 := QMPerturbation.exp_moment 2 (2 * (p + q)) (by positivity)
  simp only [pow_one] at h1 h2
  rw [h1, h2, h3]
  unfold rep
  norm_num [Nat.factorial]
  field_simp
  ring

/-- The energy (hartree) of the product `e^{-a r₁ - b r₂}` for the nuclear charge `Z`: kinetic
energy, attraction and repulsion. -/
noncomputable def direct (Z a b : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2) / 2 - Z * (a + b) + a * b * (a ^ 2 + 3 * a * b + b ^ 2) / (a + b) ^ 3

/-- The cross term between the product and its swap, per unit of overlap. -/
noncomputable def cross (Z a b : ℝ) : ℝ := a * b - Z * (a + b) + 5 / 16 * (a + b)

/-- The overlap of the product `e^{-a r₁ - b r₂}` with its swap `e^{-b r₁ - a r₂}`. -/
noncomputable def overlap (a b : ℝ) : ℝ := 64 * a ^ 3 * b ^ 3 / (a + b) ^ 6

/-- The energy of the symmetric function `e^{-a r₁ - b r₂} + e^{-b r₁ - a r₂}`. -/
noncomputable def twoExp (Z a b : ℝ) : ℝ :=
  (direct Z a b + overlap a b * cross Z a b) / (1 + overlap a b)

/-- §2.B. The Rayleigh quotient of the symmetric two-exponent function, assembled from the
integrals `ovl`, `kin`, `att`, `rep`, is `twoExp`: the symmetric mode `(h + b)/(1 + S)` of
`Molecule.lcao_roots` with `h = direct`, `S = overlap`, `b = S · cross`. -/
theorem twoExp_rayleigh (Z a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (2 * (kin a a * ovl b b + ovl a a * kin b b + 2 * kin a b * ovl a b)
        - 2 * Z * (att a a * ovl b b + ovl a a * att b b + 2 * att a b * ovl a b)
        + 2 * (rep a b + rep ((a + b) / 2) ((a + b) / 2)))
      / (2 * (ovl a a * ovl b b + ovl a b ^ 2)) = twoExp Z a b := by
  have hab : 0 < a + b := add_pos ha hb
  have hπ : 0 < π := Real.pi_pos
  have hS : 0 < 1 + overlap a b := by unfold overlap; positivity
  have hN : 0 < 2 * (ovl a a * ovl b b + ovl a b ^ 2) := by unfold ovl; positivity
  rw [twoExp, div_eq_div_iff hN.ne' hS.ne']
  unfold direct cross overlap kin att rep ovl
  have e1 : a + a = 2 * a := by ring
  have e2 : b + b = 2 * b := by ring
  have e3 : (a + b) / 2 + (a + b) / 2 = a + b := by ring
  rw [e1, e2, e3]
  field_simp
  ring

/-- §2.A. With equal exponents the function is the product of two equal orbitals and the energy
is `ζ² - 2Zζ + 5ζ/8`. -/
theorem twoExp_diag (Z ζ : ℝ) (hζ : 0 < ζ) : twoExp Z ζ ζ = ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ := by
  have h1 : overlap ζ ζ = 1 := by
    unfold overlap
    field_simp
    ring
  have h2 : direct Z ζ ζ = ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ := by
    unfold direct
    field_simp
    ring
  have h3 : cross Z ζ ζ = ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ := by
    unfold cross
    ring
  rw [twoExp, h1, h2, h3]
  ring

/-- §2.B. The energy does not change when the two exponents are swapped. -/
theorem twoExp_symm (Z a b : ℝ) : twoExp Z a b = twoExp Z b a := by
  unfold twoExp direct cross overlap
  rw [add_comm b a]
  ring

/-- §2.B. The overlap of the product with its swap is at most `1`, with equality for equal
exponents: `64 a³b³ ≤ (a + b)⁶` is the inequality of the two means, cubed. -/
theorem overlap_le_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    overlap a b ≤ 1 ∧ overlap a a = 1 := by
  have hab : 0 < a + b := add_pos ha hb
  constructor
  · rw [overlap, div_le_one (by positivity)]
    have h : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    calc 64 * a ^ 3 * b ^ 3 = (4 * (a * b)) ^ 3 := by ring
      _ ≤ ((a + b) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
      _ = (a + b) ^ 6 := by ring
  · unfold overlap
    field_simp
    ring

/-- §2.A, §2.C. One exponent, any nuclear charge: `ζ² - 2Zζ + 5ζ/8 ≥ -(Z - 5/16)²`, with
equality at `ζ = Z - 5/16` (each electron screens `5/16` of a charge from the other). -/
theorem one_exponent_min (Z ζ : ℝ) :
    -(Z - 5 / 16) ^ 2 ≤ ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ
      ∧ (Z - 5 / 16) ^ 2 - 2 * Z * (Z - 5 / 16) + 5 / 8 * (Z - 5 / 16) = -(Z - 5 / 16) ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (ζ - (Z - 5 / 16))]
  · ring

/-- §2.A. Helium in four steps (hartree): no repulsion `-4`; first order `-4 + 5/4 = -2.75`; one
exponent `-(27/16)²`; two exponents `twoExp 2 2.183 1.189`; the measured value
`-79.005155 eV / 27.211386 eV` lies below all the variational values and above `-4`, and all of
them lie below the threshold `-2`. -/
theorem helium_ladder :
    (-4 : ℝ) + 5 / 4 = -2.75
      ∧ (-4 : ℝ) < -(79.005155 / hartree)
      ∧ -(79.005155 / hartree) < twoExp 2 2.183 1.189
      ∧ twoExp 2 2.183 1.189 < -(27 / 16 : ℝ) ^ 2
      ∧ -(27 / 16 : ℝ) ^ 2 < -2.75 ∧ (-2.75 : ℝ) < -2 := by
  unfold twoExp direct cross overlap hartree
  norm_num

/-- §2.A, the numbers: the sum of the two ionization energies is `79.005155 eV`, which is
between `2.90338` and `2.90339` hartree; the two-exponent energy is between `-2.87567` and
`-2.87566` hartree; in electronvolts the four steps are `-108.85`, `-74.83`, `-77.49`,
`-78.25`; of the binding `0.90339` of the second electron, one exponent gives `93.8 %` and two
exponents `96.9 %`. -/
theorem helium_numbers :
    (24.587389 : ℝ) + 54.417766 = 79.005155
      ∧ (2.90338 : ℝ) < 79.005155 / hartree ∧ (79.005155 : ℝ) / hartree < 2.90339
      ∧ (-2.87567 : ℝ) < twoExp 2 2.183 1.189 ∧ twoExp 2 2.183 1.189 < -2.87566
      ∧ (-108.85 : ℝ) < -4 * hartree ∧ (-4 : ℝ) * hartree < -108.84
      ∧ (-74.84 : ℝ) < -2.75 * hartree ∧ (-2.75 : ℝ) * hartree < -74.83
      ∧ (-77.49 : ℝ) < -(27 / 16) ^ 2 * hartree ∧ -(27 / 16 : ℝ) ^ 2 * hartree < -77.48
      ∧ (-78.26 : ℝ) < twoExp 2 2.183 1.189 * hartree
      ∧ twoExp 2 2.183 1.189 * hartree < -78.25
      ∧ (0.938 : ℝ) < ((27 / 16) ^ 2 - 2) / (79.005155 / hartree - 2)
      ∧ ((27 / 16 : ℝ) ^ 2 - 2) / (79.005155 / hartree - 2) < 0.939
      ∧ (0.969 : ℝ) < (-twoExp 2 2.183 1.189 - 2) / (79.005155 / hartree - 2)
      ∧ (-twoExp 2 2.183 1.189 - 2) / (79.005155 / hartree - 2) < 0.970 := by
  unfold twoExp direct cross overlap hartree
  norm_num

/-- §2.C. The negative hydrogen ion with one exponent: the best energy is `-(11/16)²`, and it
lies above the threshold `-1/2`, so this function proves nothing. -/
theorem hydride_one_exponent :
    (∀ ζ : ℝ, -(11 / 16 : ℝ) ^ 2 ≤ ζ ^ 2 - 2 * 1 * ζ + 5 / 8 * ζ)
      ∧ ((1 : ℝ) - 5 / 16 = 11 / 16) ∧ (-(1 / 2) : ℝ) < -(11 / 16) ^ 2 := by
  refine ⟨fun ζ => ?_, by norm_num, by norm_num⟩
  nlinarith [sq_nonneg (ζ - 11 / 16)]

/-- §2.C. Chandrasekhar's two exponents `1.03925` and `0.28309`: the energy is between
`-0.51331` and `-0.51330` hartree, below the threshold `-1/2`. -/
theorem hydride_two_exponents :
    twoExp 1 1.03925 0.28309 < -(1 / 2) ∧
      (-0.51331 : ℝ) < twoExp 1 1.03925 0.28309 ∧
      twoExp 1 1.03925 0.28309 < -0.51330 := by
  unfold twoExp direct cross overlap
  norm_num

/-- §2.C, the numbers: the trial function binds the second electron by between `0.3619` and
`0.3620 eV`, which is `48 %` of the measured affinity `0.754195 eV`; the threshold of
photodetachment `hc/0.754195 eV` is between `1643.9` and `1644.0 nm`. -/
theorem hydride_binding :
    (0.3619 : ℝ) < (-twoExp 1 1.03925 0.28309 - 1 / 2) * hartree
      ∧ (-twoExp 1 1.03925 0.28309 - 1 / 2) * hartree < 0.3620
      ∧ (0.479 : ℝ) < (-twoExp 1 1.03925 0.28309 - 1 / 2) * hartree / 0.754195
      ∧ (-twoExp 1 1.03925 0.28309 - 1 / 2) * hartree / 0.754195 < 0.481
      ∧ (1643.9 : ℝ) < planck * light / charge * 1e9 / 0.754195
      ∧ planck * light / charge * 1e9 / 0.754195 < 1644.0 := by
  unfold twoExp direct cross overlap hartree planck light charge
  norm_num

/-! ## §3: an atom in a field -/

/-- §3.A. The Bohr magneton as a frequency and as a temperature: `μ_B/h` is between `13.9962`
and `13.9963 GHz/T`, and `μ_B/k_B` between `0.67171` and `0.67172 K/T`. -/
theorem zeeman_units :
    (13.9962 : ℝ) < magneton * charge / planck / 1e9
      ∧ magneton * charge / planck / 1e9 < 13.9963
      ∧ (0.67171 : ℝ) < magneton * charge / boltzmann
      ∧ magneton * charge / boltzmann < 0.67172 := by
  unfold magneton charge planck boltzmann
  norm_num

/-- §3.A. A line of wavelength `λ = hc/E` whose upper level rises by `δ` moves to
`hc/(E + δ)`: the shift is `λ²δ/(hc + λδ)`, which is `λ²δ/hc` to first order. -/
theorem zeeman_wavelength (hc lam d : ℝ) (hhc : 0 < hc) (hl : 0 < lam) (hd : 0 ≤ d) :
    lam - hc / (hc / lam + d) = lam ^ 2 * d / (hc + lam * d) := by
  have h1 : 0 < hc + lam * d := by positivity
  have h2 : 0 < hc / lam + d := by positivity
  field_simp
  ring

/-- §3.A, the number: at `500 nm` and one tesla the shift `λ²μ_B/hc` and the exact shift are
both between `0.01167` and `0.01168 nm`; at `0.3 T` the shift is between `0.00350` and
`0.00351 nm`. -/
theorem zeeman_wavelength_number :
    (0.01167 : ℝ) < 500 ^ 2 * magneton / (planck * light / charge * 1e9)
      ∧ (500 : ℝ) ^ 2 * magneton / (planck * light / charge * 1e9) < 0.01168
      ∧ (0.01167 : ℝ) < 500 ^ 2 * magneton / (planck * light / charge * 1e9 + 500 * magneton)
      ∧ (500 : ℝ) ^ 2 * magneton / (planck * light / charge * 1e9 + 500 * magneton) < 0.01168
      ∧ (0.00350 : ℝ) < 500 ^ 2 * (0.3 * magneton) / (planck * light / charge * 1e9)
      ∧ (500 : ℝ) ^ 2 * (0.3 * magneton) / (planck * light / charge * 1e9) < 0.00351 := by
  unfold magneton charge planck light
  norm_num

/-- §3.A. The linear shift `(eħ/2m) B` equals the quadratic shift `(e²a²/4m) B²` of the ground
state exactly at `B = 2ħ/(e a²)`. -/
theorem critical_field (e hbar m a B : ℝ) (he : 0 < e) (hm : 0 < m) (ha : 0 < a) (hB : B ≠ 0) :
    e * hbar / (2 * m) * B = e ^ 2 * a ^ 2 / (4 * m) * B ^ 2 ↔ B = 2 * hbar / (e * a ^ 2) := by
  have h1 : e * a ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff h1]
  constructor
  · intro h
    have h2 : e * hbar / (2 * m) * B * (4 * m) = e ^ 2 * a ^ 2 / (4 * m) * B ^ 2 * (4 * m) := by
      rw [h]
    field_simp at h2
    linear_combination (-1 / 2 : ℝ) * h2
  · intro h
    have h2 : hbar = B * (e * a ^ 2) / 2 := by linarith
    rw [h2]
    field_simp
    ring

/-- §3.A, the number: `2ħ/(e a₀²) = h/(π e a₀²)` is between `4.70 · 10⁵` and `4.71 · 10⁵ T`. -/
theorem critical_field_number :
    (4.70e5 : ℝ) < planck / (π * charge * bohr ^ 2)
      ∧ planck / (π * charge * bohr ^ 2) < 4.71e5 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold planck charge bohr
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- §3.B. The radial integrals of the level `n = 2` of hydrogen (`a₀ = 1`,
`R₂₀ = (1 - r/2) e^{-r/2}/√2`, `R₂₁ = r e^{-r/2}/(2√6)`): both functions have norm one, and with
the angular factor `1/√3` the matrix element of `z` between `2s` and `2p₀` is
`(1/24) ∫ (2r⁴ - r⁵) e^{-r} dr = -3`. -/
theorem stark_radial :
    1 / 2 * ((∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-r))
        - (∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-r))
        + 1 / 4 * ∫ r in Set.Ioi (0 : ℝ), r ^ 4 * Real.exp (-r)) = 1
      ∧ 1 / 24 * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * Real.exp (-r)) = 1
      ∧ 1 / 24 * (2 * (∫ r in Set.Ioi (0 : ℝ), r ^ 4 * Real.exp (-r))
          - ∫ r in Set.Ioi (0 : ℝ), r ^ 5 * Real.exp (-r)) = -3 := by
  have h2 := QMPerturbation.exp_moment 2 1 one_pos
  have h3 := QMPerturbation.exp_moment 3 1 one_pos
  have h4 := QMPerturbation.exp_moment 4 1 one_pos
  have h5 := QMPerturbation.exp_moment 5 1 one_pos
  simp only [one_mul] at h2 h3 h4 h5
  rw [h2, h3, h4, h5]
  norm_num [Nat.factorial]

/-- §3.B. The angular factor: the mean of `cos² θ` over the sphere is
`(1/2) ∫_{-1}^{1} u² du = 1/3`. -/
theorem stark_angular : (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, u ^ 2 = 1 / 3 := by
  rw [integral_pow]
  norm_num

/-- The perturbation `e ℰ z` on the level `n = 2` in the basis `ψ₂₀₀, ψ₂₁₀, ψ₂₁₁, ψ₂₁₋₁`, in
units of `e a₀ ℰ`. -/
def starkW : Matrix (Fin 4) (Fin 4) ℝ := !![0, -3, 0, 0; -3, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- §3.B. The symmetric matrix `starkW` has the eigenvalues `3`, `-3`, `0`, `0`: the mixtures
`ψ₂₀₀ ∓ ψ₂₁₀` move by `±3 e a₀ ℰ`, the states `ψ₂₁±₁` do not move. -/
theorem stark_levels :
    starkW *ᵥ (![1, -1, 0, 0] : Fin 4 → ℝ) = (3 : ℝ) • (![1, -1, 0, 0] : Fin 4 → ℝ)
      ∧ starkW *ᵥ (![1, 1, 0, 0] : Fin 4 → ℝ) = (-3 : ℝ) • (![1, 1, 0, 0] : Fin 4 → ℝ)
      ∧ starkW *ᵥ (![0, 0, 1, 0] : Fin 4 → ℝ) = 0
      ∧ starkW *ᵥ (![0, 0, 0, 1] : Fin 4 → ℝ) = 0
      ∧ starkWᵀ = starkW := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [starkW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> simp [starkW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> simp [starkW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> simp [starkW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [starkW, Matrix.transpose_apply]

/-- §3.B, the numbers: `3 a₀ · 10⁷ V/m` is between `1.5875` and `1.5876 meV`, which is between
`383.8` and `383.9 GHz`; the atomic unit of field `E_h/(e a₀)` is between `5.1422 · 10¹¹` and
`5.1423 · 10¹¹ V/m`; the shift of the ground state `-(9/4) (ℰ/ℰ₀)²` hartree is between
`-2.316 · 10⁻⁸` and `-2.315 · 10⁻⁸ eV`. -/
theorem stark_numbers :
    (1.5875e-3 : ℝ) < 3 * bohr * 1e7 ∧ 3 * bohr * 1e7 < (1.5876e-3 : ℝ)
      ∧ (383.8 : ℝ) < 3 * bohr * 1e7 * charge / planck / 1e9
      ∧ 3 * bohr * 1e7 * charge / planck / 1e9 < 383.9
      ∧ (5.1422e11 : ℝ) < hartree / bohr ∧ hartree / bohr < (5.1423e11 : ℝ)
      ∧ (-2.316e-8 : ℝ) < -(9 / 4) * (1e7 / (hartree / bohr)) ^ 2 * hartree
      ∧ -(9 / 4) * (1e7 / (hartree / bohr)) ^ 2 * hartree < (-2.315e-8 : ℝ) := by
  unfold bohr charge planck hartree
  norm_num

/-- §3.B. The first-order function of the ground state in a field (Dalgarno and Lewis): for
`g(r) = (r + r²/2) e^{-r}`, `g' = (1 - r²/2) e^{-r}`, `g'' = (-1 - r + r²/2) e^{-r}`, and
`-(g'' + 2g'/r - 2g/r²)/2 - g/r + g/2 = r e^{-r}`: the function `g(r) cos θ` solves
`(H₀ - E₁) ψ = z e^{-r}` for hydrogen in atomic units. -/
theorem dalgarno_lewis (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => (r + r ^ 2 / 2) * Real.exp (-r)) ((1 - r ^ 2 / 2) * Real.exp (-r)) r
      ∧ HasDerivAt (fun r : ℝ => (1 - r ^ 2 / 2) * Real.exp (-r))
          ((-1 - r + r ^ 2 / 2) * Real.exp (-r)) r
      ∧ -((-1 - r + r ^ 2 / 2) * Real.exp (-r) + 2 / r * ((1 - r ^ 2 / 2) * Real.exp (-r))
              - 2 / r ^ 2 * ((r + r ^ 2 / 2) * Real.exp (-r))) / 2
            - (r + r ^ 2 / 2) * Real.exp (-r) / r + (r + r ^ 2 / 2) * Real.exp (-r) / 2
          = r * Real.exp (-r) := by
  have he : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-r)) r :=
    (QMPerturbation.hydrogen_ground r hr).1
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ⟨?_, ?_, ?_⟩
  · have hp : HasDerivAt (fun r : ℝ => r + r ^ 2 / 2) (1 + 2 * r / 2) r :=
      (hasDerivAt_id' r).add (h2.div_const 2)
    exact (hp.mul he).congr_deriv (by ring)
  · have hp : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 2) (-(2 * r / 2)) r :=
      (h2.div_const 2).const_sub 1
    exact (hp.mul he).congr_deriv (by ring)
  · field_simp
    ring

/-- §3.B. The polarizability of the ground state of hydrogen: with the density `4r²e^{-2r}` the
mean of `r³` is `15/2` (the mean of `r²` is `3`, `QMPerturbation.r2_mean`), the shift of second
order is `-(1/3)(3 + (1/2)(15/2)) ℰ² = -(9/4) ℰ²`, so `α = 9/2` in atomic units. -/
theorem polarizability :
    (∫ r in Set.Ioi (0 : ℝ), 4 * (r ^ 5 * Real.exp (-(2 * r))) = 15 / 2)
      ∧ (1 / 3 : ℝ) * (3 + 1 / 2 * (15 / 2)) = 9 / 4 ∧ 2 * (9 / 4 : ℝ) = 9 / 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [MeasureTheory.integral_const_mul, QMPerturbation.exp_moment 5 2 (by norm_num)]
  norm_num [Nat.factorial]

/-- §3.C. Width and lifetime, `Γ = ħ/τ`: the rate `6.2648 · 10⁸ 1/s` gives a lifetime between
`1.596` and `1.597 ns`; for `τ = 1.596 ns` the width is between
`4.124 · 10⁻⁷` and `4.125 · 10⁻⁷ eV`, and `Γ/h = 1/(2πτ)` between `99.72` and `99.73 MHz`. -/
theorem width_lifetime :
    (1.596e-9 : ℝ) < 1 / 6.2648e8 ∧ 1 / 6.2648e8 < (1.597e-9 : ℝ)
      ∧ (4.124e-7 : ℝ) < planck / (2 * π * charge * 1.596e-9)
      ∧ planck / (2 * π * charge * 1.596e-9) < 4.125e-7
      ∧ (99.72 : ℝ) < 1 / (2 * π * 1.596e-9 * 1e6)
      ∧ 1 / (2 * π * 1.596e-9 * 1e6) < 99.73 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold planck charge
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- §3.C. The line of a decaying state is a Lorentzian `(Γ/2)²/(x² + (Γ/2)²)`; it falls to one
half exactly at `|x| = Γ/2`, so `Γ` is its full width at half maximum. -/
theorem lorentzian_half_width (Γ x : ℝ) (hΓ : 0 < Γ) :
    (Γ / 2) ^ 2 / (x ^ 2 + (Γ / 2) ^ 2) = 1 / 2 ↔ |x| = Γ / 2 := by
  have h1 : 0 < x ^ 2 + (Γ / 2) ^ 2 := by positivity
  have h2 : |x| = Γ / 2 ↔ x ^ 2 = (Γ / 2) ^ 2 := by
    rw [sq_eq_sq_iff_abs_eq_abs, abs_of_pos (half_pos hΓ)]
  rw [h2, div_eq_iff h1.ne']
  constructor <;> intro h <;> linarith

/-- §3.C. The threshold of photoionization of hydrogen: from the measured ionization energy
`13.598435 eV` it is between `91.175` and `91.176 nm`; Schrödinger's formula with the reduced
mass, `1/R_H`, gives between `91.176` and `91.177 nm`. -/
theorem lyman_limit :
    (91.175 : ℝ) < planck * light / charge * 1e9 / 13.598435
      ∧ planck * light / charge * 1e9 / 13.598435 < 91.176
      ∧ (91.176 : ℝ) < 1e9 / (10973731.568157 / (1 + emass / 1.67262192595e-27))
      ∧ (1e9 : ℝ) / (10973731.568157 / (1 + emass / 1.67262192595e-27)) < 91.177 := by
  unfold planck light charge emass
  norm_num

/-! ## §4: a molecule and a slowly turning field -/

/-- §4.A. The reduced masses of H³⁵Cl and D³⁵Cl in atomic mass units: between `0.97959` and
`0.97960`, and between `1.90441` and `1.90442`. -/
theorem hcl_reduced_mass :
    (0.97959 : ℝ) < 1.00782503 * 34.96885269 / (1.00782503 + 34.96885269)
      ∧ (1.00782503 : ℝ) * 34.96885269 / (1.00782503 + 34.96885269) < 0.97960
      ∧ (1.90441 : ℝ) < 2.01410178 * 34.96885269 / (2.01410178 + 34.96885269)
      ∧ (2.01410178 : ℝ) * 34.96885269 / (2.01410178 + 34.96885269) < 1.90442 := by
  norm_num

/-- The reduced mass of H³⁵Cl in kilograms. -/
noncomputable def hclMass : ℝ := 1.00782503 * 34.96885269 / (1.00782503 + 34.96885269) * amu

/-- §4.A. The bond of HCl from its rotational constant `B = 1059.341 1/m`:
`r² = h/(8π² c μ B)`, and `r` is between `1.27455` and `1.27456 Å`. -/
theorem hcl_bond :
    (1.27455e-10 : ℝ) ^ 2 < planck / (8 * π ^ 2 * light * hclMass * 1059.341)
      ∧ planck / (8 * π ^ 2 * light * hclMass * 1059.341) < (1.27456e-10 : ℝ) ^ 2 := by
  have h1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := by
    have := Real.pi_gt_d6
    gcongr
  have h2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := by
    have := Real.pi_lt_d6
    gcongr
  unfold planck light hclMass amu
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- §4.A. The small parameter of Born and Oppenheimer for HCl: `ε⁴ = m_e/μ`, and `ε` is
between `0.15383` and `0.15384`. -/
theorem hcl_epsilon :
    (0.15383 : ℝ) ^ 4 < emass / hclMass ∧ emass / hclMass < (0.15384 : ℝ) ^ 4 := by
  unfold emass hclMass amu
  norm_num

/-- §4.A. The two quanta of HCl: the vibration `hc · 2990.946 1/cm` is between `0.3708` and
`0.3709 eV`, the first rotational line `hc · 2B`, `B = 10.59341 1/cm`, between `2.6268` and
`2.6269 meV`, and their ratio between `141.1` and `141.2`. -/
theorem hcl_quanta :
    (0.3708 : ℝ) < planck * light * 299094.6 / charge
      ∧ planck * light * 299094.6 / charge < 0.3709
      ∧ (2.6268e-3 : ℝ) < planck * light * (2 * 1059.341) / charge
      ∧ planck * light * (2 * 1059.341) / charge < 2.6269e-3
      ∧ (141.1 : ℝ) < 299094.6 / (2 * 1059.341) ∧ (299094.6 : ℝ) / (2 * 1059.341) < 141.2 := by
  unfold planck light charge
  norm_num

/-- §4.A. The rotational quantum on the scale of Born and Oppenheimer:
`ħ²/(μ r²) = (m/μ) (a₀/r)² · ħ²/(m a₀²)`, that is `ε⁴ (a₀/r)²` hartree
(the vibrational one is `ε² √k`, `Molecule.vib_quantum`). -/
theorem hcl_rotation_scale (hbar m μ a r : ℝ) (hm : m ≠ 0) (hμ : μ ≠ 0) (ha : a ≠ 0)
    (hr : r ≠ 0) : hbar ^ 2 / (μ * r ^ 2) = m / μ * (a / r) ^ 2 * (hbar ^ 2 / (m * a ^ 2)) := by
  field_simp

/-- §4.A. The isotope on the same curve (`Molecule.isotope`): the ratio of the reduced masses of
HCl and DCl is between `0.51438` and `0.51439`; it predicts the rotational constant of DCl
between `5.4490` and `5.4491 1/cm`, and its square root predicts the vibrational constant
between `2145.11` and `2145.12 1/cm`. -/
theorem isotope_dcl :
    (0.51438 : ℝ) < 1.00782503 * 34.96885269 / (1.00782503 + 34.96885269)
        / (2.01410178 * 34.96885269 / (2.01410178 + 34.96885269))
      ∧ (1.00782503 : ℝ) * 34.96885269 / (1.00782503 + 34.96885269)
        / (2.01410178 * 34.96885269 / (2.01410178 + 34.96885269)) < 0.51439
      ∧ (5.4490 : ℝ) < 10.59341 * (1.00782503 * 34.96885269 / (1.00782503 + 34.96885269)
        / (2.01410178 * 34.96885269 / (2.01410178 + 34.96885269)))
      ∧ (10.59341 : ℝ) * (1.00782503 * 34.96885269 / (1.00782503 + 34.96885269)
        / (2.01410178 * 34.96885269 / (2.01410178 + 34.96885269))) < 5.4491
      ∧ (2145.11 / 2990.946 : ℝ) ^ 2 < 1.00782503 * 34.96885269 / (1.00782503 + 34.96885269)
        / (2.01410178 * 34.96885269 / (2.01410178 + 34.96885269))
      ∧ (1.00782503 : ℝ) * 34.96885269 / (1.00782503 + 34.96885269)
        / (2.01410178 * 34.96885269 / (2.01410178 + 34.96885269)) < (2145.12 / 2990.946) ^ 2 := by
  norm_num

/-- §4.B. Berry's phase `-π(1 - cos θ)` of a spin on a cone: `-π/2` for `θ = 60°`, `-π` on the
equator; the solid angle of the cone of `60°` is `π`
(the general statement is `QMAdiabatic.berry_phase_latitude`). -/
theorem cone_phase :
    -π * (1 - Real.cos (π / 3)) = -(π / 2) ∧ -π * (1 - Real.cos (π / 2)) = -π
      ∧ 2 * π * (1 - Real.cos (π / 3)) = π := by
  rw [Real.cos_pi_div_three, Real.cos_pi_div_two]
  refine ⟨by ring, by ring, by ring⟩

/-- §4.B. In the frame that turns with the field (rate `x` in units of the Larmor frequency) the
spin sees the constant field `(sin θ, 0, cos θ - x)`, of length `√(1 - 2x cos θ + x²)`. -/
theorem effective_field (θ x : ℝ) :
    Real.sin θ ^ 2 + (Real.cos θ - x) ^ 2 = 1 - 2 * x * Real.cos θ + x ^ 2 := by
  linear_combination Real.sin_sq_add_cos_sq θ

/-- §4.B. The length of the field in the rotating frame against its first-order value: for
`c² ≤ 1` and `1 - xc > 0`,
`1 - xc ≤ √(1 - 2xc + x²) ≤ 1 - xc + x²(1 - c²)/(2(1 - xc))`. -/
theorem nonadiabatic_bound (c x : ℝ) (hc : c ^ 2 ≤ 1) (hx : 0 < 1 - x * c) :
    1 - x * c ≤ Real.sqrt (1 - 2 * x * c + x ^ 2) ∧
      Real.sqrt (1 - 2 * x * c + x ^ 2)
        ≤ 1 - x * c + x ^ 2 * (1 - c ^ 2) / (2 * (1 - x * c)) := by
  have hs : 0 ≤ x ^ 2 * (1 - c ^ 2) := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hc)
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · have hd : 0 ≤ x ^ 2 * (1 - c ^ 2) / (2 * (1 - x * c)) := div_nonneg hs (by linarith)
    have he : 2 * (1 - x * c) * (x ^ 2 * (1 - c ^ 2) / (2 * (1 - x * c)))
        = x ^ 2 * (1 - c ^ 2) := by
      field_simp
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (x ^ 2 * (1 - c ^ 2) / (2 * (1 - x * c)))]

/-- §4.B. The exact phase of one lap. The state that returns to itself has the phase
`π - (π/x) √(1 - 2xc + x²)`; it is the dynamical phase `-π/x`, plus `π(1 + c)`, which is Berry's
`-π(1 - c)` up to a full turn, minus an error `δ` with `0 ≤ δ ≤ π x (1 - c²)/(2(1 - xc))`: the
error vanishes linearly as the field turns more slowly. -/
theorem lap_phase (c x : ℝ) (hc : c ^ 2 ≤ 1) (hx0 : 0 < x) (hx : 0 < 1 - x * c) :
    0 ≤ π / x * Real.sqrt (1 - 2 * x * c + x ^ 2) - (π / x - π * c)
      ∧ π / x * Real.sqrt (1 - 2 * x * c + x ^ 2) - (π / x - π * c)
          ≤ π * x * (1 - c ^ 2) / (2 * (1 - x * c)) := by
  obtain ⟨h1, h2⟩ := nonadiabatic_bound c x hc hx
  have hp : 0 < π / x := div_pos Real.pi_pos hx0
  have e1 : π / x - π * c = π / x * (1 - x * c) := by
    field_simp
  have e2 : π * x * (1 - c ^ 2) / (2 * (1 - x * c))
      = π / x * (x ^ 2 * (1 - c ^ 2) / (2 * (1 - x * c))) := by
    field_simp
  rw [e1, e2, ← mul_sub]
  constructor
  · exact mul_nonneg hp.le (by linarith)
  · exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-- §4.B, the numbers of our choice: a neutron (`γ = 1.83247174 · 10⁸ 1/(s T)`) in `1 mT` has
the Larmor frequency between `29164` and `29165 Hz`; if the field goes round the cone in `1 ms`,
the ratio `x = Ω/ω_L` is between `0.03428` and `0.03429`, the dynamical phase `ω_L T/2` between
`91.62` and `91.63 rad`, and for `θ = 60°` the bound of the error of `lap_phase` is between
`0.0410` and `0.0412 rad`. -/
theorem neutron_numbers :
    (29164 : ℝ) < 183247.174 / (2 * π) ∧ (183247.174 : ℝ) / (2 * π) < 29165
      ∧ (0.03428 : ℝ) < 2 * π * 1000 / 183247.174 ∧ 2 * π * 1000 / 183247.174 < (0.03429 : ℝ)
      ∧ (91.62 : ℝ) < 183247.174 * 1e-3 / 2 ∧ (183247.174 : ℝ) * 1e-3 / 2 < 91.63
      ∧ (0.0410 : ℝ) < π * (2 * π * 1000 / 183247.174) * (1 - (1 / 2) ^ 2)
          / (2 * (1 - 2 * π * 1000 / 183247.174 * (1 / 2)))
      ∧ π * (2 * π * 1000 / 183247.174) * (1 - (1 / 2 : ℝ) ^ 2)
          / (2 * (1 - 2 * π * 1000 / 183247.174 * (1 / 2))) < 0.0412 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hx1 : (0.03428 : ℝ) < 2 * π * 1000 / 183247.174 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hx2 : 2 * π * 1000 / 183247.174 < (0.03429 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  refine ⟨?_, ?_, hx1, hx2, by norm_num, by norm_num, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · set x : ℝ := 2 * π * 1000 / 183247.174 with hx
    have hx0 : 0 < x := by linarith
    have hp1 : (3.141592 : ℝ) * 0.03428 < π * x := by nlinarith
    have hp2 : π * x < (3.141593 : ℝ) * 0.03429 := by nlinarith
    have hden : (0 : ℝ) < 2 * (1 - x * (1 / 2)) := by linarith
    constructor
    · rw [lt_div_iff₀ hden]
      nlinarith
    · rw [div_lt_iff₀ hden]
      nlinarith

/-! ## §5: many bosons -/

/-- The critical temperature of the ideal Bose gas in kelvin, `(2πħ²/(m k_B)) (n/ζ(3/2))^{2/3}`
with `2πħ² = h²/(2π)`, for the mass `m` (kg) and the density `n` (1/m³); `ζ(3/2) = 2.612375` is
an input. -/
noncomputable def boseTc (m n : ℝ) : ℝ :=
  planck ^ 2 / (2 * π * m * boltzmann) * (n / 2.612375) ^ (2 / 3 : ℝ)

/-- §5.A. The scaling of the critical temperature: `T_c ∝ n^{2/3}/m`. -/
theorem tc_scaling (m₁ m₂ n₁ n₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) : boseTc m₁ n₁ / boseTc m₂ n₂ = m₂ / m₁ * (n₁ / n₂) ^ (2 / 3 : ℝ) := by
  have e : n₁ / n₂ = n₁ / 2.612375 / (n₂ / 2.612375) := by field_simp
  have h2 : (n₂ / 2.612375) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hp : planck ≠ 0 := by unfold planck; norm_num
  have hk : boltzmann ≠ 0 := by unfold boltzmann; norm_num
  rw [e, Real.div_rpow (by positivity) (by positivity)]
  unfold boseTc
  field_simp

/-- §5.A. Liquid helium-4 as an ideal gas: the density `145 kg/m³` is between `2.1816 · 10²⁸`
and `2.1817 · 10²⁸` atoms per cubic metre, and the critical temperature is between `3.134` and
`3.135 K` (measured: `2.1768 K`). -/
theorem helium_tc :
    (2.1816e28 : ℝ) < 145 / (4.002602 * amu) ∧ 145 / (4.002602 * amu) < (2.1817e28 : ℝ)
      ∧ (3.134 : ℝ) < boseTc (4.002602 * amu) (145 / (4.002602 * amu))
      ∧ boseTc (4.002602 * amu) (145 / (4.002602 * amu)) < 3.135 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨by unfold amu; norm_num, by unfold amu; norm_num, ?_⟩
  unfold boseTc
  refine root_bounds (Alo := planck ^ 2 / (2 * 3.141593 * (4.002602 * amu) * boltzmann))
    (Ahi := planck ^ 2 / (2 * 3.141592 * (4.002602 * amu) * boltzmann))
    (xlo := 145 / (4.002602 * amu) / 2.612375) (xhi := 145 / (4.002602 * amu) / 2.612375)
    ?_ ?_ ?_ ?_ le_rfl le_rfl (by norm_num) ?_ ?_
  · unfold planck amu boltzmann; positivity
  · unfold planck amu boltzmann
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold planck amu boltzmann
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold amu; positivity
  · unfold planck amu boltzmann; norm_num
  · unfold planck amu boltzmann; norm_num

/-- §5.A. A gas of rubidium-87 at `10²⁰` atoms per cubic metre: the critical temperature is
between `398.3` and `398.4 nK`. -/
theorem rubidium_tc :
    (398.3e-9 : ℝ) < boseTc (86.909181 * amu) 1e20
      ∧ boseTc (86.909181 * amu) 1e20 < 398.4e-9 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold boseTc
  refine root_bounds (Alo := planck ^ 2 / (2 * 3.141593 * (86.909181 * amu) * boltzmann))
    (Ahi := planck ^ 2 / (2 * 3.141592 * (86.909181 * amu) * boltzmann))
    (xlo := 1e20 / 2.612375) (xhi := 1e20 / 2.612375)
    ?_ ?_ ?_ (by norm_num) le_rfl le_rfl (by norm_num) ?_ ?_
  · unfold planck amu boltzmann; positivity
  · unfold planck amu boltzmann
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold planck amu boltzmann
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold planck amu boltzmann; norm_num
  · unfold planck amu boltzmann; norm_num

/-- §5.A. At the transition `n λ³ = ζ(3/2)`: the thermal wavelength is `ζ(3/2)^{1/3}` mean
distances, between `1.377` and `1.378`. -/
theorem thermal_wavelength_ratio :
    (1.377 : ℝ) ^ 3 < 2.612375 ∧ (2.612375 : ℝ) < 1.378 ^ 3 := by
  norm_num

/-- §5.A. The condensed fraction `1 - (T/T_c)^{3/2}` (`QMFock.condensate_fraction`) at half the
critical temperature is between `0.6464` and `0.6465`. -/
theorem condensed_half :
    (0.6464 : ℝ) < 1 - (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ∧ 1 - (1 / 2 : ℝ) ^ (3 / 2 : ℝ) < 0.6465 := by
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have e : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
    norm_num
  constructor <;> nlinarith

/-- §5.B. The uniform state of the Gross–Pitaevskii energy `E = g N²/(2V)`: the pressure is
`-dE/dV = g n²/2`, and `dP/dn = g n` is `m c²` for the speed of sound `c`
(the chemical potential `dE/dN = g n` is `QMFock.multiplier_is_derivative`). -/
theorem gp_pressure_sound (g N V n : ℝ) (hV : V ≠ 0) :
    HasDerivAt (fun v : ℝ => g * N ^ 2 / (2 * v)) (-(g * (N / V) ^ 2 / 2)) V
      ∧ HasDerivAt (fun s : ℝ => g * s ^ 2 / 2) (g * n) n := by
  constructor
  · have h := ((hasDerivAt_id' V).const_mul 2).inv (by simpa using hV)
    have h' := h.const_mul (g * N ^ 2)
    refine (h'.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun v => by simp [div_eq_mul_inv]
    · field_simp
  · have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * n) n := by simpa using hasDerivAt_pow 2 n
    exact ((h1.const_mul g).div_const 2).congr_deriv (by ring)

/-- §5.B. Two lengths of the uniform condensate with `g = 4πħ²a/m`: the healing length
`ξ² = 1/(8π n a)` satisfies `ħ²/(2mξ²) = g n`, and with the speed of sound `c² = g n/m` the
product is fixed, `(m c ξ)² = ħ²/2`. -/
theorem gp_lengths (hbar m a n : ℝ) (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) :
    hbar ^ 2 / (2 * m * (1 / (8 * π * n * a))) = 4 * π * hbar ^ 2 * a / m * n
      ∧ m ^ 2 * (4 * π * hbar ^ 2 * a / m * n / m) * (1 / (8 * π * n * a)) = hbar ^ 2 / 2 := by
  have hπ : 0 < π := Real.pi_pos
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- §5.B, the numbers for rubidium-87 with `a = 100 a₀` and `n = 10²⁰ 1/m³`: the chemical
potential `g n = h² a n/(π m)` is between `37.11` and `37.12 nK`, the healing length between
`0.2742` and `0.2743 μm`, the speed of sound between `1.884` and `1.885 mm/s`, and `n a³`
between `1.48 · 10⁻⁵` and `1.49 · 10⁻⁵`. -/
theorem gp_numbers :
    (37.11e-9 : ℝ) < planck ^ 2 * (100 * bohr) * 1e20 / (π * (86.909181 * amu) * boltzmann)
      ∧ planck ^ 2 * (100 * bohr) * 1e20 / (π * (86.909181 * amu) * boltzmann) < 37.12e-9
      ∧ (0.2742e-6 : ℝ) ^ 2 < 1 / (8 * π * 1e20 * (100 * bohr))
      ∧ 1 / (8 * π * 1e20 * (100 * bohr)) < (0.2743e-6 : ℝ) ^ 2
      ∧ (1.884e-3 : ℝ) ^ 2 < planck ^ 2 * (100 * bohr) * 1e20 / (π * (86.909181 * amu) ^ 2)
      ∧ planck ^ 2 * (100 * bohr) * 1e20 / (π * (86.909181 * amu) ^ 2) < (1.885e-3 : ℝ) ^ 2
      ∧ (1.48e-5 : ℝ) < 1e20 * (100 * bohr) ^ 3 ∧ 1e20 * (100 * bohr) ^ 3 < (1.49e-5 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold planck bohr amu boltzmann
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- §5.B. The chemical potential against the critical temperature of the ideal gas:
`g n/(k_B T_c) = 2 a n^{1/3} ζ(3/2)^{2/3}`, the scattering length in units of the mean distance,
up to a factor. -/
theorem gp_over_tc (m a n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    planck ^ 2 * a * n / (π * m) / (boltzmann * boseTc m n)
      = 2 * a * n ^ (1 / 3 : ℝ) * (2.612375 : ℝ) ^ (2 / 3 : ℝ) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hp : planck ≠ 0 := by unfold planck; norm_num
  have hk : boltzmann ≠ 0 := by unfold boltzmann; norm_num
  have h1 : n ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have h2 : (2.612375 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h3 : n = n ^ (1 / 3 : ℝ) * n ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn]
    norm_num
  unfold boseTc
  rw [Real.div_rpow hn.le (by norm_num)]
  field_simp
  nth_rewrite 1 [h3]
  ring

/-- §5.B, the number: for `a = 100 a₀` and `n = 10²⁰ 1/m³` the cube of the ratio of
`gp_over_tc`, `8 a³ n ζ(3/2)²`, is between `0.0931³` and `0.0932³`: the interaction is nine per
cent of `k_B T_c`. -/
theorem gp_over_tc_number :
    (0.0931 : ℝ) ^ 3 < 8 * (100 * bohr) ^ 3 * 1e20 * 2.612375 ^ 2
      ∧ 8 * (100 * bohr) ^ 3 * 1e20 * (2.612375 : ℝ) ^ 2 < 0.0932 ^ 3 := by
  unfold bohr
  norm_num

/-! ## §6: many fermions -/

/-- §6. Counting the states of a Fermi sea: two spin states for every cell `(2π)³/V` of the
ball of radius `k_F` give the density `k_F³/(3π²)`. -/
theorem fermi_count (kF : ℝ) : 2 * (4 * π / 3 * kF ^ 3) / (2 * π) ^ 3 = kF ^ 3 / (3 * π ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- §6. The mean kinetic energy in the Fermi sea is `3/5` of the Fermi energy:
`∫₀^{k_F} k⁴ dk / ∫₀^{k_F} k² dk = (3/5) k_F²`. -/
theorem fermi_mean_energy (kF : ℝ) (h : 0 < kF) :
    (∫ k in (0 : ℝ)..kF, k ^ 4) / (∫ k in (0 : ℝ)..kF, k ^ 2) = 3 / 5 * kF ^ 2 := by
  rw [integral_pow, integral_pow]
  have h1 : kF ≠ 0 := h.ne'
  field_simp
  ring

/-- The Fermi energy (joule) of a gas of density `n` (1/m³) of fermions of spin one half and
mass `m` (kg): `(h²/8m) (3n/π)^{2/3}`. -/
noncomputable def fermiEnergy (m n : ℝ) : ℝ := planck ^ 2 / (8 * m) * (3 * n / π) ^ (2 / 3 : ℝ)

/-- §6. The two forms of the Fermi energy agree: `(h²/8m)(3n/π)^{2/3} = ħ² k_F²/(2m)` with
`ħ = h/2π` and `k_F² = (3π²n)^{2/3}`. -/
theorem fermi_energy_form (m n : ℝ) (hm : 0 < m) (hn : 0 ≤ n) :
    fermiEnergy m n = (planck / (2 * π)) ^ 2 / (2 * m) * (3 * π ^ 2 * n) ^ (2 / 3 : ℝ) := by
  have hπ : 0 < π := Real.pi_pos
  have e : 3 * π ^ 2 * n = π ^ 3 * (3 * n / π) := by
    field_simp
  have e3 : (π ^ 3) ^ (2 / 3 : ℝ) = π ^ 2 := by
    rw [← Real.rpow_natCast π 3, ← Real.rpow_mul hπ.le]
    have e' : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [e', Real.rpow_natCast]
  rw [e, Real.mul_rpow (by positivity) (by positivity), e3]
  unfold fermiEnergy
  field_simp
  ring

/-- The density of conduction electrons of copper, one per atom: `8.96 g/cm³`, `63.546 g/mol`. -/
noncomputable def copperDensity : ℝ := 8.96e6 / 63.546 * 6.02214076e23

/-- §6. Copper has between `8.491 · 10²⁸` and `8.492 · 10²⁸` conduction electrons per cubic
metre. -/
theorem copper_density :
    (8.491e28 : ℝ) < copperDensity ∧ copperDensity < (8.492e28 : ℝ) := by
  unfold copperDensity
  norm_num

/-- §6. The Fermi energy of copper is between `7.044` and `7.045 eV`. -/
theorem copper_fermi_energy :
    (7.044 : ℝ) < fermiEnergy emass copperDensity / charge
      ∧ fermiEnergy emass copperDensity / charge < 7.045 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have e : fermiEnergy emass copperDensity / charge
      = planck ^ 2 / (8 * emass * charge) * (3 * copperDensity / π) ^ (2 / 3 : ℝ) := by
    unfold fermiEnergy
    have : charge ≠ 0 := by unfold charge; norm_num
    have : emass ≠ 0 := by unfold emass; norm_num
    field_simp
  rw [e]
  refine root_bounds (Alo := planck ^ 2 / (8 * emass * charge))
    (Ahi := planck ^ 2 / (8 * emass * charge))
    (xlo := 3 * copperDensity / 3.141593) (xhi := 3 * copperDensity / 3.141592)
    ?_ le_rfl le_rfl ?_ ?_ ?_ (by norm_num) ?_ ?_
  · unfold planck emass charge; positivity
  · unfold copperDensity; positivity
  · unfold copperDensity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold copperDensity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold planck emass charge copperDensity; norm_num
  · unfold planck emass charge copperDensity; norm_num

/-- §6. The scales of the Fermi sea of copper: the Fermi temperature `E_F/k_B` is between
`81740` and `81760 K`, and the Fermi velocity `√(2E_F/m)` between `1.574 · 10⁶` and
`1.575 · 10⁶ m/s`. -/
theorem copper_fermi_scales :
    (81740 : ℝ) < fermiEnergy emass copperDensity / boltzmann
      ∧ fermiEnergy emass copperDensity / boltzmann < 81760
      ∧ (1.574e6 : ℝ) ^ 2 < 2 * fermiEnergy emass copperDensity / emass
      ∧ 2 * fermiEnergy emass copperDensity / emass < (1.575e6 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := copper_fermi_energy
  have hc : (0 : ℝ) < charge := by unfold charge; norm_num
  rw [lt_div_iff₀ hc] at h1
  rw [div_lt_iff₀ hc] at h2
  set EF : ℝ := fermiEnergy emass copperDensity with hEF
  unfold charge at h1 h2
  unfold boltzmann emass
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

end QMExamplesAtoms
