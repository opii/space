import SpaceLean.Models
import SpaceLean.IntroAffine

/-!
# Geometry from mirrors, in both absolute planes
(lesson `ehg_congruence_pencils_bundles`)

A *mirror* is told by distances alone: an isometry that is not the identity
and keeps two different points (`IsMirror`). Its *axis* is the set of the
points that it keeps. From this one notion the file proves the theorems of
Lučić's book on reflections and pencils (chapter 2, with §25 and §31) for
every *absolute plane* (`AbsolutePlane`): Euclid's plane `ℂ`, the hyperbolic
plane `ℍ` (Mathlib's upper half-plane), and these planes with another unit of
length. That the axioms of absolute geometry with continuity have no other
planes is a classical theorem, which is not proved here.

In every absolute plane:

* **Congruence.** Equal distances satisfy the axioms of the third group
  (`segment_transport`, `triangle_rigid`, `five_segments`), and angles are
  compared by chords (`chord_test`).
* **Mirrors and motions.** A mirror undoes itself; every isometry is a product
  of at most three mirrors and is either direct or indirect; two mirrors
  commute exactly when they are equal or perpendicular; three mirrors make one
  mirror or a glide reflection.
* **Pencils**, by the definition of the book: a set of lines in which the
  product of any three mirrors is a mirror, and which cannot be enlarged. Two
  lines lie in exactly one pencil (`one_pencil`); the motion `S_b S_a` keeps
  only the pencil and the mutual position of its mirrors (`same_motion_iff`).
* **Triangles and epicycles.** The perpendicular bisectors of a triangle lie
  in one pencil, and so do its altitudes; its inner bisectors meet; through
  three points goes exactly one epicycle. The altitudes of a triangle without
  an obtuse angle bisect the angles of the triangle of their feet.

Then the two planes, with coordinates:

* **Euclid's plane.** The mirrors are the maps `z ↦ e^{2iα} conj (z - p) + p`.
  Two of them make a turn by twice the angle or a shift by twice the distance,
  and there are two kinds of pencils.
* **The hyperbolic plane.** The mirrors are the matrices of determinant `-1`
  and trace `0`. In the disc coordinate at a point (`polar`) two mirrors make
  a turn by twice the angle again; along a common perpendicular they make the
  dilation `z ↦ e^{2d} z`; two lines with a common end on the edge make the
  third motion, the horocyclic rotation. There are three kinds of pencils.

The last section goes to Euclid's space of every dimension `n`, where at most
`n + 1` mirrors make any isometry.

The proofs in an absolute plane are synthetic. They start from a few facts
(`Facts`) that are computed once in `ℂ` and once in `ℍ`. One of them is the
space of normals (`Normals`): every line has a unit normal, unique up to its
sign, in a space of dimension three with a symmetric form, and three mirrors
make one mirror exactly when their normals are linearly dependent.
-/

open scoped ComplexConjugate UpperHalfPlane Matrix
open Complex

namespace Mirrors

/-! ## Definitions -/

/-- **An absolute plane** (§1): a metric space similar to Euclid's plane `ℂ`
or to the hyperbolic plane `ℍ`. The axioms of absolute geometry leave open
whether Playfair's axiom holds or fails (Lučić, §26 and §30). That, with
continuity, each of the two cases has only one plane, up to the unit of
length, is a classical theorem, which is not proved here. -/
class AbsolutePlane (X : Type*) [MetricSpace X] : Prop where
  similar : Nonempty (X ≃ᵈ ℂ) ∨ Nonempty (X ≃ᵈ ℍ)

instance : AbsolutePlane ℂ := ⟨.inl ⟨.refl ℂ⟩⟩

instance : AbsolutePlane ℍ := ⟨.inr ⟨.refl ℍ⟩⟩

section Definitions

variable {X : Type*} [MetricSpace X]

/-- **A mirror** (§2; Lučić, §15), told by distances alone: an isometry that
is not the identity and keeps two different points. -/
def IsMirror (m : X → X) : Prop :=
  Isometry m ∧ (∃ z, m z ≠ z) ∧ ∃ p q : X, p ≠ q ∧ m p = p ∧ m q = q

/-- **The axis** of a mirror (§2): the line of the points that it keeps. -/
def axis (m : X → X) : Set X := {z | m z = z}

/-- **Perpendicular lines**, told by their mirrors: two different mirrors that
commute (§2; Lučić, Theorem 15.8). -/
def Perp (m n : X → X) : Prop := m ≠ n ∧ m ∘ n = n ∘ m

/-- **A triangle** (§1): three points that do not lie on one line. -/
def Triangle (A B C : X) : Prop :=
  ¬ ∃ s : X → X, IsMirror s ∧ s A = A ∧ s B = B ∧ s C = C

/-- **A pencil of lines** (§3.A; Lučić, §16), as a set of mirrors: the product
of any three of them is a mirror, and no other line can be added. -/
def IsPencil (P : Set (X → X)) : Prop :=
  (∀ a ∈ P, IsMirror a) ∧
  (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, IsMirror (c ∘ b ∘ a)) ∧
  ∀ p, IsMirror p → (∀ a ∈ P, ∀ b ∈ P, IsMirror (p ∘ b ∘ a)) → p ∈ P

/-- The product of a list of maps (§2); the last one acts first. -/
def product (l : List (X → X)) : X → X := l.foldr (· ∘ ·) id

end Definitions

/-! ## What the two planes have in common -/

private structure Normals (X : Type*) [MetricSpace X] where
  B : LinearMap.BilinForm ℝ (Fin 3 → ℝ)
  R : (Fin 3 → ℝ) → (X → X) → Prop
  symm : ∀ a b, B a b = B b a
  unit : ∀ {a m}, R a m → B a a = 1
  mirror : ∀ {a m}, R a m → IsMirror m
  normal : ∀ {m}, IsMirror m → ∃ a, R a m
  exist : ∀ {a}, B a a = 1 → ∃ m, R a m
  eq_iff : ∀ {a b m n}, R a m → R b n → (m = n ↔ b = a ∨ b = -a)
  refl : ∀ {a b m n}, R a m → R b n → R (b - (2 * B a b) • a) (m ∘ n ∘ m)
  three : ∀ {a b c m n k}, R a m → R b n → R c k →
    (IsMirror (k ∘ n ∘ m) ↔ Matrix.det ![a, b, c] = 0)

private structure Facts (X : Type*) [MetricSpace X] : Prop where
  swap : ∀ A B : X, A ≠ B → ∃ m, IsMirror m ∧ m A = B ∧
    ∀ Z, dist Z A = dist Z B → m Z = Z
  parity : ∀ a b : X → X, IsMirror a → IsMirror b → ¬ IsMirror (b ∘ a)
  four : ∀ a b c d : X → X, IsMirror a → IsMirror b → IsMirror c →
    IsMirror d → ∃ m n, IsMirror m ∧ IsMirror n ∧ d ∘ c ∘ b ∘ a = n ∘ m
  line : ∃ (s : X → X) (γ : ℝ → X),
    IsMirror s ∧ Isometry γ ∧ Set.range γ = axis s
  between : ∀ A B M : X, dist A M + dist M B = dist A B →
    ∀ l, IsMirror l → l A = A → l B = B → l M = M
  normals : Nonempty (Normals X)

section Swap

variable {X : Type*} [MetricSpace X]

namespace Normals

variable (N : Normals X)

include N

/-- If `1 - ε ⟨a, c⟩ > 0`, the normalized difference `c - ε a` is the normal
of a mirror that exchanges the lines of `a` and `c`. -/
private theorem swap {a c : Fin 3 → ℝ} {m k : X → X} (ha : N.R a m)
    (hc : N.R c k) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : 0 < 1 - ε * N.B a c) :
    ∃ n, IsMirror n ∧ n ∘ m ∘ n = k := by
  have ua := N.unit ha
  have uc := N.unit hc
  have ε2 : ε * ε = 1 := mul_self_eq_one_iff.mpr hε
  set t := N.B a c with ht
  have ht' : N.B c a = t := N.symm _ _
  have h2 : (0 : ℝ) < 2 * (1 - ε * t) := by linarith
  set r := √(2 * (1 - ε * t)) with hr
  have r0 : r ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have rr : r * r = 2 * (1 - ε * t) := Real.mul_self_sqrt h2.le
  have hu : N.B (r⁻¹ • (c - ε • a)) (r⁻¹ • (c - ε • a)) = 1 := by
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul, ua, uc, ← ht, ht']
    field_simp
    rw [sq, rr]
    linear_combination ε2
  obtain ⟨n, hn⟩ := N.exist hu
  refine ⟨n, N.mirror hn, ?_⟩
  rw [N.eq_iff (N.refl hn ha) hc]
  have hB : N.B (r⁻¹ • (c - ε • a)) a = r⁻¹ * (t - ε) := by
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul, ua, ht', mul_one]
  have e : a - (2 * N.B (r⁻¹ • (c - ε • a)) a) • r⁻¹ • (c - ε • a) =
      ε • c := by
    have h3 : 2 * (r⁻¹ * (t - ε)) * r⁻¹ = -ε := by
      field_simp
      rw [sq, rr]
      linear_combination -2 * t * ε2
    rw [hB, smul_smul, h3, smul_sub, smul_smul, neg_mul, ε2]
    module
  rw [e]
  rcases hε with rfl | rfl
  · exact .inl (by simp)
  · exact .inr (by simp)

end Normals

end Swap

/-! ## The plane of Euclid -/

private lemma mul_conj_one {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hu]; norm_num

private lemma norm_one_of {u : ℂ} (h : u * conj u = 1) : ‖u‖ = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, ← ofReal_one, ofReal_inj] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp h

/-- **The isometries of Euclid's plane** (§2): `z ↦ u z + v` and
`z ↦ u z̄ + v` with `|u| = 1`. -/
theorem euclid_isometry_iff {f : ℂ → ℂ} : Isometry f ↔
    ∃ u v : ℂ, ‖u‖ = 1 ∧
      ((∀ z, f z = u * z + v) ∨ ∀ z, f z = u * conj z + v) := by
  constructor
  · intro hf
    let A := hf.affineIsometryOfStrictConvexSpace
    have hA : ∀ z, f z = A.linearIsometry z + f 0 := by
      intro z
      have := A.map_vadd 0 z
      simpa [A] using this
    obtain ⟨a, ha⟩ := linear_isometry_complex
      (A.linearIsometry.toLinearIsometryEquiv rfl)
    refine ⟨a, f 0, a.norm_coe, ?_⟩
    rcases ha with ha | ha
    · refine Or.inl fun z => ?_
      have h := congrArg (fun e : ℂ ≃ₗᵢ[ℝ] ℂ => e z) ha
      simp only [LinearIsometry.coe_toLinearIsometryEquiv, rotation_apply]
        at h
      rw [hA z, h]
    · refine Or.inr fun z => ?_
      have h := congrArg (fun e : ℂ ≃ₗᵢ[ℝ] ℂ => e z) ha
      simp only [LinearIsometry.coe_toLinearIsometryEquiv,
        LinearIsometryEquiv.trans_apply, rotation_apply, conjLIE_apply] at h
      rw [hA z, h]
  · rintro ⟨u, v, hu, h | h⟩
    · refine Isometry.of_dist_eq fun x y => ?_
      rw [h, h, dist_eq_norm, dist_eq_norm,
        show u * x + v - (u * y + v) = u * (x - y) by ring, norm_mul, hu,
        one_mul]
    · refine Isometry.of_dist_eq fun x y => ?_
      rw [h, h, dist_eq_norm, dist_eq_norm,
        show u * conj x + v - (u * conj y + v) = u * conj (x - y) by
          rw [map_sub]; ring, norm_mul, hu, one_mul, norm_conj]

/-- The unit number `e^{iα}` and its powers. -/
private lemma exp_facts (α : ℝ) : exp (α * I) * conj (exp (α * I)) = 1 ∧
    exp (2 * α * I) = exp (α * I) ^ 2 := by
  refine ⟨mul_conj_one (norm_exp_ofReal_mul_I α), ?_⟩
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- A map `z ↦ u z̄ + v` with `|u| = 1` and `u v̄ + v = 0` is a mirror, and
every mirror is such a map. -/
private theorem euclid_mirror {m : ℂ → ℂ} : IsMirror m ↔
    ∃ u v : ℂ, ‖u‖ = 1 ∧ u * conj v + v = 0 ∧ ∀ z, m z = u * conj z + v := by
  constructor
  · rintro ⟨hm, ⟨z, hz⟩, p, q, hpq, hp, hq⟩
    obtain ⟨u, v, hu, h | h⟩ := euclid_isometry_iff.mp hm
    · exfalso
      rw [h] at hp hq hz
      have h1 : (u - 1) * (p - q) = 0 := by linear_combination hp - hq
      rcases mul_eq_zero.mp h1 with h2 | h2
      · have hu1 : u = 1 := by linear_combination h2
        rw [hu1] at hp hz
        apply hz
        linear_combination hp
      · exact hpq (by linear_combination h2)
    · refine ⟨u, v, hu, ?_, h⟩
      rw [h] at hp
      have hv : v = p - u * conj p := by linear_combination hp
      have := mul_conj_one hu
      rw [hv, map_sub, map_mul, conj_conj]
      linear_combination (-p) * this
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨euclid_isometry_iff.mpr ⟨u, v, hu, .inr h⟩, ?_⟩
    -- a square root `w` of `u`; the axis is `v / 2 + ℝ w`
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
    have hw1 : ‖w‖ = 1 := by
      have : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hu]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp this
    have hww := mul_conj_one hw1
    have w0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw1; norm_num at hw1
    refine ⟨⟨v / 2 + I * w, fun e => ?_⟩, v / 2, v / 2 + w, ?_, ?_, ?_⟩
    · rw [h, map_add, map_mul, conj_I, map_div₀, map_ofNat, ← hw] at e
      have : I * w = 0 := by
        rw [← hw] at hv
        linear_combination (-1 / 2) * e + (1 / 4) * hv - (I * w / 2) * hww
      exact mul_ne_zero I_ne_zero w0 this
    · intro e
      exact w0 (by linear_combination -e)
    · rw [h, map_div₀, map_ofNat]
      linear_combination (1 / 2) * hv
    · rw [h, map_add, map_div₀, map_ofNat, ← hw]
      rw [← hw] at hv
      linear_combination (1 / 2) * hv + w * hww

/-- **The mirrors of Euclid's plane** (§2) are the maps
`z ↦ e^{2iα} · conj (z - p) + p`. -/
theorem euclid_mirror_iff {m : ℂ → ℂ} : IsMirror m ↔
    ∃ (α : ℝ) (p : ℂ), ∀ z, m z = exp (2 * α * I) * conj (z - p) + p := by
  rw [euclid_mirror]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨u.arg / 2, v / 2, fun z => ?_⟩
    have e : exp (2 * ((u.arg / 2 : ℝ) : ℂ) * I) = u := by
      have := norm_mul_exp_arg_mul_I u
      rw [hu, ofReal_one, one_mul] at this
      rw [← this]
      congr 1
      push_cast
      rw [this]
      ring
    rw [h, e, map_sub, map_div₀, map_ofNat]
    linear_combination (1 / 2) * hv
  · rintro ⟨α, p, h⟩
    have hu : ‖exp (2 * α * I)‖ = 1 := by
      have := norm_exp_ofReal_mul_I (2 * α)
      push_cast at this
      exact this
    have hc := mul_conj_one hu
    refine ⟨_, p - exp (2 * α * I) * conj p, hu, ?_, fun z => ?_⟩
    · rw [map_sub, map_mul, conj_conj]
      linear_combination (-p) * hc
    · rw [h, map_sub]; ring

/-- **The axis of a mirror of Euclid's plane** (§2) is the line through `p` in
the direction `e^{iα}`. -/
theorem euclid_axis {m : ℂ → ℂ} {α : ℝ} {p : ℂ}
    (h : ∀ z, m z = exp (2 * α * I) * conj (z - p) + p) :
    axis m = {z | ∃ t : ℝ, z = p + t * exp (α * I)} := by
  obtain ⟨h1, h2⟩ := exp_facts α
  ext z
  change m z = z ↔ _
  rw [h, h2]
  constructor
  · intro hz
    -- `(z - p) e^{-iα}` is real
    have hr : conj ((z - p) * conj (exp (α * I))) =
        (z - p) * conj (exp (α * I)) := by
      rw [map_mul, conj_conj]
      linear_combination conj (exp (α * I)) * hz -
        (exp (α * I) * conj (z - p)) * h1
    obtain ⟨t, ht⟩ := conj_eq_iff_real.mp hr
    refine ⟨t, ?_⟩
    rw [← ht]
    linear_combination (-(z - p)) * h1
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, map_mul, conj_ofReal]
    linear_combination (t * exp (α * I)) * h1

/-- **Two mirrors make a direct motion** (§2, the Reference Point): in
Euclid's plane the products of two mirrors are exactly the maps `z ↦ u z + v`
with `|u| = 1`. -/
theorem euclid_two_iff {f : ℂ → ℂ} :
    (∃ m n, IsMirror m ∧ IsMirror n ∧ f = n ∘ m) ↔
      ∃ u v : ℂ, ‖u‖ = 1 ∧ ∀ z, f z = u * z + v := by
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    obtain ⟨u, v, hu, -, h⟩ := euclid_mirror.mp hm
    obtain ⟨u', v', hu', -, h'⟩ := euclid_mirror.mp hn
    refine ⟨u' * conj u, u' * conj v + v', by
      rw [norm_mul, norm_conj, hu, hu', one_mul], fun z => ?_⟩
    rw [Function.comp_apply, h', h, map_add, map_mul, conj_conj]
    ring
  · rintro ⟨u, v, hu, h⟩
    have hc := mul_conj_one hu
    -- the first mirror is `z ↦ a z̄`
    obtain ⟨a, ha, hav⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ u * a * conj v + v = 0 := by
      by_cases hv : v = 0
      · exact ⟨1, norm_one, by rw [hv]; simp⟩
      · have hv' : conj v ≠ 0 := (map_ne_zero _).mpr hv
        refine ⟨-(v * conj u) / conj v, ?_, ?_⟩
        · rw [norm_div, norm_neg, norm_mul, norm_conj, norm_conj, hu, mul_one,
            div_self (norm_ne_zero_iff.mpr hv)]
        · field_simp
          linear_combination (-v) * hc
    have hac := mul_conj_one ha
    refine ⟨fun z => a * conj z + 0, fun z => u * a * conj z + v,
      euclid_mirror.mpr ⟨a, 0, ha, by simp, fun _ => rfl⟩,
      euclid_mirror.mpr ⟨u * a, v, by rw [norm_mul, hu, ha, one_mul], hav,
        fun _ => rfl⟩, funext fun z => ?_⟩
    change f z = u * a * conj (a * conj z + 0) + v
    rw [h, add_zero, map_mul, conj_conj]
    linear_combination (-(u * z)) * hac

/-- A map cannot be `z ↦ u z + v` and `z ↦ u' z̄ + v'` at once. -/
private lemma direct_ne {u v u' v' : ℂ} (hu : ‖u‖ = 1)
    (h : ∀ z : ℂ, u * z + v = u' * conj z + v') : False := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h I
  rw [map_zero] at h0
  rw [map_one] at h1
  rw [conj_I] at h2
  have e1 : u = u' := by linear_combination h1 - h0
  have e2 : u * I = 0 := by
    rw [← e1] at h2 h0
    linear_combination (1 / 2) * h2 - (1 / 2) * h0
  rcases mul_eq_zero.mp e2 with e | e
  · rw [e, norm_zero] at hu; norm_num at hu
  · exact I_ne_zero e

private theorem euclid_facts_swap (A B : ℂ) (h : A ≠ B) : ∃ m, IsMirror m ∧
    m A = B ∧ ∀ Z, dist Z A = dist Z B → m Z = Z := by
  have hAB : B - A ≠ 0 := sub_ne_zero.mpr h.symm
  have hAB' : conj (B - A) ≠ 0 := (map_ne_zero _).mpr hAB
  set u := -(B - A) / conj (B - A) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_neg, norm_conj, div_self
      (norm_ne_zero_iff.mpr hAB)]
  have huc := mul_conj_one hu1
  have e : u * conj (B - A) = -(B - A) := by
    rw [hu]; field_simp
  rw [map_sub] at e
  refine ⟨fun z => u * conj z + (B - u * conj A), euclid_mirror.mpr
    ⟨u, _, hu1, ?_, fun _ => rfl⟩, ?_, fun Z hZ => ?_⟩
  · rw [map_sub, map_mul, conj_conj]
    linear_combination e - A * huc
  · ring
  · -- `|Z - A|² = |Z - B|²`
    have h1 : (Z - A) * conj (Z - A) = (Z - B) * conj (Z - B) := by
      rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq,
        ← dist_eq_norm, ← dist_eq_norm, hZ]
    simp only [map_sub] at h1
    apply mul_right_cancel₀ hAB'
    rw [map_sub]
    linear_combination (conj Z - conj A) * e - h1

private theorem euclid_facts_between (A B M : ℂ)
    (h : dist A M + dist M B = dist A B) (l : ℂ → ℂ) (hl : IsMirror l)
    (hA : l A = A) (hB : l B = B) : l M = M := by
  obtain ⟨u, v, -, -, hl⟩ := euclid_mirror.mp hl
  obtain ⟨t, -, rfl⟩ := dist_add_dist_eq_iff.mp h
  rw [hl] at hA hB ⊢
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul,
    map_add, map_mul, map_sub, conj_ofReal]
  linear_combination (1 - t) * hA + t * hB

/-! ### Normals -/

/-- Three vectors are linearly dependent exactly when their determinant
vanishes. -/
private theorem dependent_iff (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = 0 ↔ ¬ LinearIndependent ℝ ![a, b, c] := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![a, b, c]
  have h : LinearIndependent ℝ ![a, b, c] ↔ M.det ≠ 0 :=
    (Matrix.linearIndependent_row_iff_isUnit (A := M)).trans
      ((Matrix.isUnit_iff_isUnit_det M).trans isUnit_iff_ne_zero)
  rw [h, not_not]

/-- **The mirror in the line `a₀ x + a₁ y = a₂`** of Euclid's plane (§2), for
a unit normal, `a₀² + a₁² = 1`. -/
def lineMirror (a : Fin 3 → ℝ) (z : ℂ) : ℂ :=
  z - 2 * (a 0 * z.re + a 1 * z.im - a 2 : ℝ) * (a 0 + a 1 * I)

/-- The number `a₀ + a₁ i` of a normal. -/
private noncomputable def nu (a : Fin 3 → ℝ) : ℂ := a 0 + a 1 * I

private lemma nu_conj (a : Fin 3 → ℝ) : conj (nu a) = a 0 - a 1 * I := by
  simp [nu, sub_eq_add_neg]

private lemma nu_unit {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 ^ 2 = 1) :
    nu a * conj (nu a) = 1 := by
  have h' : ((a 0 : ℂ)) ^ 2 + (a 1 : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [nu_conj, nu]
  linear_combination h' - (a 1 : ℂ) ^ 2 * I_sq

private lemma lineMirror_eq {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 ^ 2 = 1)
    (z : ℂ) : lineMirror a z = -(nu a) ^ 2 * conj z + 2 * a 2 * nu a := by
  have h1 := nu_unit h
  have h2 : ((a 0 * z.re + a 1 * z.im - a 2 : ℝ) : ℂ) =
      (z * conj (nu a) + conj z * nu a) / 2 - a 2 := by
    rw [nu_conj, nu]
    apply Complex.ext <;> simp <;> ring
  rw [lineMirror, h2]
  change z - 2 * _ * nu a = _
  linear_combination (-z) * h1

/-- **Every mirror of Euclid's plane is the mirror in a line**
`a₀ x + a₁ y = a₂` (§2). -/
theorem euclid_line_iff {m : ℂ → ℂ} : IsMirror m ↔
    ∃ a : Fin 3 → ℝ, a 0 ^ 2 + a 1 ^ 2 = 1 ∧ m = lineMirror a := by
  rw [euclid_mirror]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-u) two_pos
    have hw1 : ‖w‖ = 1 := by
      have : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, norm_neg, hu]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp this
    have hww := mul_conj_one hw1
    -- `v w̄` is real
    obtain ⟨d, hd⟩ := conj_eq_iff_real.mp
      (show conj (v * conj w) = v * conj w by
      rw [map_mul, conj_conj]
      linear_combination (-conj w) * hv + conj v * conj w * hw -
        conj v * w * hww)
    refine ⟨![w.re, w.im, d / 2], ?_, funext fun z => ?_⟩
    · have := normSq_eq_norm_sq w
      rw [hw1, normSq_apply] at this
      simp only [Matrix.cons_val]
      linarith
    · have hn : nu ![w.re, w.im, d / 2] = w := by simp [nu, re_add_im]
      have hs : (![w.re, w.im, d / 2] : Fin 3 → ℝ) 0 ^ 2 +
          (![w.re, w.im, d / 2] : Fin 3 → ℝ) 1 ^ 2 = 1 := by
        have := normSq_eq_norm_sq w
        rw [hw1, normSq_apply] at this
        simp only [Matrix.cons_val]
        linarith
      rw [h, lineMirror_eq hs, hn, hw]
      have e : (((![w.re, w.im, d / 2] : Fin 3 → ℝ) 2 : ℝ) : ℂ) = d / 2 := by
        simp
      rw [e, ← hd]
      linear_combination (-v) * hww
  · rintro ⟨a, ha, rfl⟩
    have h1 := nu_unit ha
    refine ⟨-(nu a) ^ 2, 2 * a 2 * nu a, ?_, ?_, lineMirror_eq ha⟩
    · rw [norm_neg, norm_pow, norm_one_of h1, one_pow]
    · simp only [map_mul, map_ofNat, conj_ofReal]
      linear_combination (-2 * a 2 * nu a) * h1

/-- The coefficients of a map `z ↦ u z̄ + v` are its own. -/
private lemma coeff {u v u' v' : ℂ}
    (h : ∀ z : ℂ, u * conj z + v = u' * conj z + v') : u = u' ∧ v = v' := by
  have h0 := h 0
  have h1 := h 1
  rw [map_zero] at h0
  rw [map_one] at h1
  exact ⟨by linear_combination h1 - h0, by linear_combination h0⟩

private theorem euclid_eq_iff {a b : Fin 3 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) :
    lineMirror a = lineMirror b ↔ b = a ∨ b = -a := by
  have h1 := nu_unit ha
  have a0 : nu a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  constructor
  · intro h
    obtain ⟨e1, e2⟩ := coeff (u' := -(nu b) ^ 2) (v' := 2 * b 2 * nu b)
      fun z => by rw [← lineMirror_eq ha, h, lineMirror_eq hb]
    have e3 : nu b ^ 2 = nu a ^ 2 := by linear_combination e1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e3 with e | e
    · left
      have e4 : (b 2 : ℂ) = a 2 := by
        rw [e] at e2
        have : (2 * nu a) * (b 2 - a 2) = 0 := by linear_combination -e2
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
          (mul_ne_zero two_ne_zero a0))
      have r := congrArg re e
      have i := congrArg im e
      simp [nu] at r i
      ext k
      fin_cases k
      · exact r
      · exact i
      · exact_mod_cast e4
    · right
      have e4 : (b 2 : ℂ) = -a 2 := by
        rw [e] at e2
        have : (2 * nu a) * (b 2 + a 2) = 0 := by linear_combination e2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left
          (mul_ne_zero two_ne_zero a0))
      have r := congrArg re e
      have i := congrArg im e
      simp [nu] at r i
      ext k
      fin_cases k
      · exact r
      · exact i
      · exact_mod_cast e4
  · rintro (rfl | rfl)
    · rfl
    · funext z
      simp only [lineMirror, Pi.neg_apply]
      push_cast
      ring

/-- The form of the normals: the scalar product of the directions. -/
private noncomputable def euclidForm : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => a 0 * b 0 + a 1 * b 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma euclidForm_apply (a b : Fin 3 → ℝ) :
    euclidForm a b = a 0 * b 0 + a 1 * b 1 := rfl

private theorem euclid_refl {a b : Fin 3 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) :
    (b - (2 * euclidForm a b) • a) 0 ^ 2 +
        (b - (2 * euclidForm a b) • a) 1 ^ 2 = 1 ∧
      lineMirror a ∘ lineMirror b ∘ lineMirror a =
        lineMirror (b - (2 * euclidForm a b) • a) := by
  have hu : (b - (2 * euclidForm a b) • a) 0 ^ 2 +
      (b - (2 * euclidForm a b) • a) 1 ^ 2 = 1 := by
    simp only [euclidForm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hb + 4 * (a 0 * b 0 + a 1 * b 1) ^ 2 * ha
  refine ⟨hu, funext fun z => ?_⟩
  have h1 := nu_unit ha
  have h2 := nu_unit hb
  have e : nu (b - (2 * euclidForm a b) • a) = -(conj (nu b) * nu a ^ 2) := by
    have h3 : 2 * ((euclidForm a b : ℝ) : ℂ) =
        nu b * conj (nu a) + conj (nu b) * nu a := by
      rw [euclidForm_apply, nu_conj, nu_conj, nu, nu]
      push_cast
      linear_combination (2 * a 1 * b 1 : ℂ) * I_sq
    have h4 : nu (b - (2 * euclidForm a b) • a) =
        nu b - 2 * (euclidForm a b : ℝ) * nu a := by
      simp only [nu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h4, h3]
    linear_combination (-nu b) * h1
  have e2 : (((b - (2 * euclidForm a b) • a) 2 : ℝ) : ℂ) =
      b 2 - (nu b * conj (nu a) + conj (nu b) * nu a) * a 2 := by
    have h3 : 2 * ((euclidForm a b : ℝ) : ℂ) =
        nu b * conj (nu a) + conj (nu b) * nu a := by
      rw [euclidForm_apply, nu_conj, nu_conj, nu, nu]
      push_cast
      linear_combination (2 * a 1 * b 1 : ℂ) * I_sq
    rw [← h3]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [Function.comp_apply, Function.comp_apply, lineMirror_eq hu, e, e2,
    lineMirror_eq ha, lineMirror_eq hb, lineMirror_eq ha]
  simp only [map_add, map_mul, map_neg, map_pow, conj_conj, conj_ofReal,
    map_ofNat]
  linear_combination
    (-2 * a 2 * nu a * (nu b * conj (nu b))) * h1 - (2 * a 2 * nu a) * h2

/-- **When are three mirrors one mirror?** (§3.A) In Euclid's plane the
product of the mirrors in three lines `a₀ x + a₁ y = a₂` is a mirror exactly
when the three triples `(a₀, a₁, a₂)` are linearly dependent. -/
theorem euclid_three_iff {a b c : Fin 3 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hc : c 0 ^ 2 + c 1 ^ 2 = 1) :
    IsMirror (lineMirror c ∘ lineMirror b ∘ lineMirror a) ↔
      ¬ LinearIndependent ℝ ![a, b, c] := by
  have h1 := nu_unit ha
  have h2 := nu_unit hb
  have h3 := nu_unit hc
  rw [← dependent_iff]
  set x := nu a with hx
  set y := nu b with hy
  set w := nu c with hw
  -- the product is `z ↦ U z̄ + V`
  set U := -(w * conj y * x) ^ 2 with hU
  set V := 2 * a 2 * w ^ 2 * conj y ^ 2 * x - 2 * b 2 * w ^ 2 * conj y +
    2 * c 2 * w with hV
  have e : ∀ z, (lineMirror c ∘ lineMirror b ∘ lineMirror a) z =
      U * conj z + V := by
    intro z
    rw [Function.comp_apply, Function.comp_apply, lineMirror_eq hc,
      lineMirror_eq hb, lineMirror_eq ha]
    simp only [map_add, map_mul, map_neg, map_pow, conj_conj, conj_ofReal,
      map_ofNat]
    rw [hU, hV]
    ring
  have hU1 : ‖U‖ = 1 := by
    rw [hU, norm_neg, norm_pow, norm_mul, norm_mul, norm_conj, norm_one_of h1,
      norm_one_of h2, norm_one_of h3]
    norm_num
  -- twice the determinant is the imaginary part of `V conj (w ȳ x)`
  have hdet : V * conj (w * conj y * x) - conj V * (w * conj y * x) =
      4 * I * (Matrix.det ![a, b, c] : ℝ) := by
    have e1 : V * conj (w * conj y * x) - conj V * (w * conj y * x) =
        2 * a 2 * (w * conj y - conj w * y)
          - 2 * b 2 * (w * conj x - conj w * x)
          + 2 * c 2 * (y * conj x - conj y * x) := by
      rw [hV]
      simp only [map_add, map_sub, map_mul, map_pow, conj_conj, conj_ofReal,
        map_ofNat]
      linear_combination
        (2 * a 2 * (w * conj y - conj w * y) * (y * conj y) * (w * conj w))
          * h1
        + ((2 * a 2 * (w * conj y - conj w * y)
          - 2 * b 2 * (w * conj x - conj w * x)) * (w * conj w)) * h2
        + (2 * a 2 * (w * conj y - conj w * y)
          - 2 * b 2 * (w * conj x - conj w * x)
          + 2 * c 2 * (y * conj x - conj y * x)) * h3
    rw [e1, ← triple_product_eq_det, cross_apply, hx, hy, hw, nu_conj,
      nu_conj, nu_conj, nu, nu, nu]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    push_cast
    ring
  have hn : w * conj y * x * conj (w * conj y * x) = 1 := by
    simp only [map_mul, conj_conj]
    linear_combination (y * conj y * (w * conj w)) * h1 + (w * conj w) * h2 +
      h3
  rw [euclid_mirror]
  constructor
  · rintro ⟨u, v, -, huv, h⟩
    obtain ⟨e1, e2⟩ := coeff fun z => (e z).symm.trans (h z)
    rw [← e1, ← e2, hU] at huv
    have : (4 * I) * (Matrix.det ![a, b, c] : ℝ) = 0 := by
      rw [← hdet]
      linear_combination conj (w * conj y * x) * huv +
        (w * conj y * x * conj V) * hn
    exact_mod_cast (mul_eq_zero.mp this).resolve_left
      (mul_ne_zero (by norm_num) I_ne_zero)
  · intro h
    rw [h, ofReal_zero, mul_zero] at hdet
    refine ⟨U, V, hU1, ?_, e⟩
    rw [hU]
    linear_combination (w * conj y * x) * hdet - V * hn

private noncomputable def euclidNormals : Normals ℂ where
  B := euclidForm
  R a m := a 0 ^ 2 + a 1 ^ 2 = 1 ∧ m = lineMirror a
  symm a b := by simp only [euclidForm_apply]; ring
  unit h := by rw [euclidForm_apply]; linarith [h.1]
  mirror h := euclid_line_iff.mpr ⟨_, h⟩
  normal h := euclid_line_iff.mp h
  exist h := ⟨_, by rw [euclidForm_apply] at h; linarith, rfl⟩
  eq_iff ha hb := by
    rw [ha.2, hb.2]
    exact euclid_eq_iff ha.1 hb.1
  refl ha hb := by
    rw [ha.2, hb.2]
    exact euclid_refl ha.1 hb.1
  three ha hb hc := by
    rw [ha.2, hb.2, hc.2, euclid_three_iff ha.1 hb.1 hc.1, dependent_iff]

/-- What the mirrors of Euclid's plane have in common with those of the
hyperbolic plane. -/
private theorem euclid_facts : Facts ℂ where
  swap := euclid_facts_swap
  parity a b ha hb h := by
    obtain ⟨u, v, hu, h1⟩ := euclid_two_iff.mp ⟨a, b, ha, hb, rfl⟩
    obtain ⟨u', v', -, -, h2⟩ := euclid_mirror.mp h
    exact direct_ne hu fun z => (h1 z).symm.trans (h2 z)
  four a b c d ha hb hc hd := by
    obtain ⟨u, v, hu, h1⟩ := euclid_two_iff.mp ⟨a, b, ha, hb, rfl⟩
    obtain ⟨u', v', hu', h2⟩ := euclid_two_iff.mp ⟨c, d, hc, hd, rfl⟩
    refine euclid_two_iff.mpr ⟨u' * u, u' * v + v', by
      rw [norm_mul, hu, hu', one_mul], fun z => ?_⟩
    change (d ∘ c) ((b ∘ a) z) = _
    rw [h1, h2]
    ring
  line := by
    refine ⟨fun z => 1 * conj z + 0, fun t => (t : ℂ), euclid_mirror.mpr
      ⟨1, 0, norm_one, by simp, fun _ => rfl⟩, ?_, ?_⟩
    · exact Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, ← ofReal_sub, norm_real, dist_eq_norm]
    · ext z
      change (∃ t : ℝ, (t : ℂ) = z) ↔ 1 * conj z + 0 = z
      rw [one_mul, add_zero, conj_eq_iff_real]
      exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
  between := euclid_facts_between
  normals := ⟨euclidNormals⟩

/-! ## The hyperbolic plane -/

/-- In the half-plane these are the mirrors of `Models` (§2): the matrices of
determinant `-1` and trace `0`, by `Models.mirror_iff`. -/
theorem half_isMirror {m : ℍ → ℍ} : IsMirror m ↔ Models.IsMirror m := Iff.rfl

/-- **Two mirrors make a direct motion** (§2, the Reference Point): in the
half-plane the products of two mirrors are exactly the maps
`z ↦ (a z + b) / (c z + d)` with `a d - b c = 1`. -/
theorem half_two_iff {f : ℍ → ℍ} :
    (∃ m n, IsMirror m ∧ IsMirror n ∧ f = n ∘ m) ↔
      ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ z, f z = g • z := by
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    exact Models.two_mirrors_iff.mp ⟨m, n, hm, hn, fun _ => rfl⟩
  · intro h
    obtain ⟨m, n, hm, hn, e⟩ := Models.two_mirrors_iff.mpr h
    exact ⟨m, n, hm, hn, funext e⟩

/-- The action of a matrix of determinant `-1`. -/
private lemma coe_neg {g : GL (Fin 2) ℝ} (h : g.val.det = -1) (z : ℍ) :
    (↑(g • z) : ℂ) = ((g.val 0 0 : ℂ) * conj (z : ℂ) + g.val 0 1) /
      ((g.val 1 0 : ℂ) * conj (z : ℂ) + g.val 1 1) := by
  have hn : ¬ 0 < g.det.val := by
    change ¬ 0 < g.val.det
    rw [h]; norm_num
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, ite_eq_right hn]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

/-- The matrix with the normal `a`. -/
private noncomputable def mat (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a 0, a 1; a 2, -a 0]

private lemma mat_det (a : Fin 3 → ℝ) :
    (mat a).det = -(a 0 ^ 2 + a 1 * a 2) := by
  rw [mat, Matrix.det_fin_two_of]; ring

private lemma mat_trace (a : Fin 3 → ℝ) : (mat a).trace = 0 := by
  rw [mat, Matrix.trace_fin_two_of]; ring

private noncomputable def gl (a : Fin 3 → ℝ)
    (h : a 0 ^ 2 + a 1 * a 2 = 1) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero (mat a) (by rw [mat_det, h]; norm_num)

private lemma gl_val {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1) :
    (gl a h).val = mat a := rfl

/-- `a` is a unit normal of the mirror `m`. -/
private def HalfNormal (a : Fin 3 → ℝ) (m : ℍ → ℍ) : Prop :=
  ∃ h : a 0 ^ 2 + a 1 * a 2 = 1, m = fun z => gl a h • z

private lemma normal_exists {m : ℍ → ℍ} (hm : IsMirror m) :
    ∃ a, HalfNormal a m := by
  obtain ⟨g, hd, ht, h⟩ := Models.mirror_iff.mp hm
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  have h1 : g.val 1 1 = -g.val 0 0 := by linarith
  have hu : (![g.val 0 0, g.val 0 1, g.val 1 0] : Fin 3 → ℝ) 0 ^ 2 +
      (![g.val 0 0, g.val 0 1, g.val 1 0] : Fin 3 → ℝ) 1 *
        (![g.val 0 0, g.val 0 1, g.val 1 0] : Fin 3 → ℝ) 2 = 1 := by
    simp only [Matrix.cons_val]
    rw [h1] at hd
    linarith
  refine ⟨_, hu, funext fun z => ?_⟩
  rw [h]
  congr 1
  apply Units.ext
  rw [gl_val hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, h1]

private lemma normal_mirror {a : Fin 3 → ℝ} {m : ℍ → ℍ} (h : HalfNormal a m) :
    IsMirror m := by
  obtain ⟨h, rfl⟩ := h
  exact Models.mirror_iff.mpr ⟨gl a h, by rw [gl_val, mat_det, h],
    by rw [gl_val, mat_trace], fun _ => rfl⟩

/-- Two matrices of determinant `-1` with the same action are equal up to the
sign. -/
private lemma same_action {g h : GL (Fin 2) ℝ} (hg : g.val.det = -1)
    (hh : h.val.det = -1) (e : ∀ z : ℍ, g • z = h • z) :
    h.val = g.val ∨ h.val = -g.val := by
  have hJ : UpperHalfPlane.J.val.det = -1 := by
    rw [UpperHalfPlane.val_J, Matrix.det_fin_two_of]; norm_num
  let g' : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨UpperHalfPlane.J.val * g.val, by rw [Matrix.det_mul, hJ, hg]; norm_num⟩
  let h' : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨UpperHalfPlane.J.val * h.val, by rw [Matrix.det_mul, hJ, hh]; norm_num⟩
  have act : ∀ (k : GL (Fin 2) ℝ) (k' : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      k'.val = UpperHalfPlane.J.val * k.val → ∀ z : ℍ,
        k' • z = UpperHalfPlane.J • (k • z) := by
    intro k k' hk z
    rw [← mul_smul]
    change (Matrix.SpecialLinearGroup.toGL k') • z = _
    congr 1
    exact Units.ext hk
  have hJJ : UpperHalfPlane.J.val * UpperHalfPlane.J.val =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← Units.val_mul, ← sq, UpperHalfPlane.J_sq, Units.val_one]
  have cancel : ∀ k : Matrix (Fin 2) (Fin 2) ℝ,
      UpperHalfPlane.J.val * (UpperHalfPlane.J.val * k) = k := fun k => by
    rw [← mul_assoc, hJJ, one_mul]
  rcases (Models.same_motion_iff g' h').mp fun z => by
    rw [act g g' rfl, act h h' rfl, e] with h1 | h1
  · left
    have := congrArg (fun k : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      UpperHalfPlane.J.val * k.val) h1
    simpa only [g', h', cancel] using this
  · right
    have := congrArg (fun k : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      UpperHalfPlane.J.val * k.val) h1
    simp only [Matrix.SpecialLinearGroup.coe_neg, mul_neg] at this
    simpa only [g', h', cancel] using this

private lemma mat_neg (a : Fin 3 → ℝ) : mat (-a) = -mat a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private lemma mat_inj {a b : Fin 3 → ℝ} (h : mat a = mat b) : a = b := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 0
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma half_eq_iff {a b : Fin 3 → ℝ} {m n : ℍ → ℍ}
    (ha : HalfNormal a m) (hb : HalfNormal b n) :
    m = n ↔ b = a ∨ b = -a := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  constructor
  · intro h
    rcases same_action (by rw [gl_val, mat_det, ha])
      (by rw [gl_val, mat_det, hb])
      (congrFun h) with h | h
    · exact .inl (mat_inj h)
    · rw [gl_val, gl_val, ← mat_neg] at h
      exact .inr (mat_inj h)
  · rintro (rfl | rfl)
    · rfl
    · funext z
      have : gl (-a) hb = -gl a ha := Units.ext (mat_neg a)
      rw [this, UpperHalfPlane.neg_smul]

/-- The form of the normals, `⟨a, b⟩ = tr (M_a M_b) / 2`. -/
private noncomputable def halfForm : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => a 0 * b 0 + (a 1 * b 2 + a 2 * b 1) / 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma halfForm_apply (a b : Fin 3 → ℝ) :
    halfForm a b = a 0 * b 0 + (a 1 * b 2 + a 2 * b 1) / 2 := rfl

private lemma half_refl {a b : Fin 3 → ℝ} {m n : ℍ → ℍ}
    (ha : HalfNormal a m) (hb : HalfNormal b n) :
    HalfNormal (b - (2 * halfForm a b) • a) (m ∘ n ∘ m) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  have e : mat a * mat b * mat a = -mat (b - (2 * halfForm a b) • a) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_two, halfForm_apply]
    · linear_combination -b 0 * ha
    · linear_combination -b 1 * ha
    · linear_combination -b 2 * ha
    · linear_combination b 0 * ha
  have hu : (b - (2 * halfForm a b) • a) 0 ^ 2 +
      (b - (2 * halfForm a b) • a) 1 *
        (b - (2 * halfForm a b) • a) 2 = 1 := by
    simp only [halfForm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hb +
      4 * (a 0 * b 0 + (a 1 * b 2 + a 2 * b 1) / 2) ^ 2 * ha
  refine ⟨hu, funext fun z => ?_⟩
  change gl a ha • gl b hb • gl a ha • z = _
  rw [← mul_smul, ← mul_smul, ← UpperHalfPlane.neg_smul]
  congr 1
  refine Units.ext ?_
  rw [Units.val_neg, Units.val_mul, Units.val_mul, gl_val, gl_val, gl_val,
    e, neg_neg]

private lemma mat_trace_three (a b c : Fin 3 → ℝ) :
    (mat c * mat b * mat a).trace = -Matrix.det ![a, b, c] := by
  rw [← triple_product_eq_det, cross_apply]
  simp [mat, Matrix.trace_fin_two, dotProduct, Fin.sum_univ_three]
  ring

/-- A product of three mirrors is a mirror when its matrix has the trace zero.
-/
private lemma half_three {g h k : GL (Fin 2) ℝ} (hg : g.val.det = -1)
    (hh : h.val.det = -1) (hk : k.val.det = -1) :
    IsMirror (fun z : ℍ => k • h • g • z) ↔
      (k.val * h.val * g.val).trace = 0 := by
  have hd : (k * h * g).val.det = -1 := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hg, hh,
      hk]
    norm_num
  have e : (fun z : ℍ => k • h • g • z) = fun z => (k * h * g) • z :=
    funext fun z => by rw [mul_smul, mul_smul]
  rw [e]
  constructor
  · intro h1
    obtain ⟨l, h2, h3, h4⟩ := Models.mirror_iff.mp h1
    rcases same_action hd h2 h4 with h5 | h5
    · rw [h5] at h3
      exact h3
    · rw [h5, Matrix.trace_neg, neg_eq_zero] at h3
      exact h3
  · intro h1
    exact Models.mirror_iff.mpr ⟨_, hd, h1, fun _ => rfl⟩

private noncomputable def halfNormals : Normals ℍ where
  B := halfForm
  R := HalfNormal
  symm a b := by simp only [halfForm_apply]; ring
  unit h := by rw [halfForm_apply]; linarith [h.1]
  mirror := normal_mirror
  normal := normal_exists
  exist h := ⟨_, by rw [halfForm_apply] at h; linarith, rfl⟩
  eq_iff := half_eq_iff
  refl := half_refl
  three ha hb hc := by
    obtain ⟨ha, rfl⟩ := ha
    obtain ⟨hb, rfl⟩ := hb
    obtain ⟨hc, rfl⟩ := hc
    refine (half_three (by rw [gl_val, mat_det, ha])
      (by rw [gl_val, mat_det, hb])
      (by rw [gl_val, mat_det, hc])).trans ?_
    rw [gl_val, gl_val, gl_val, mat_trace_three, neg_eq_zero]

/-- What a mirror of the half-plane does to a point. -/
private lemma gl_smul {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1)
    (z w : ℍ) :
    gl a h • z = w ↔
      (a 0 : ℂ) * conj (z : ℂ) + a 1 = w * (a 2 * conj (z : ℂ) - a 0) := by
  have hne : (a 2 : ℂ) * conj (z : ℂ) + ((-a 0 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg im h0
    have h2 := congrArg re h0
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h h2
      have h3 : a 0 = 0 := by linarith
      rw [h3] at h
      norm_num at h
    · exact z.im_ne_zero h1
  rw [UpperHalfPlane.ext_iff, coe_neg (by rw [gl_val, mat_det, h]), gl_val]
  change ((a 0 : ℂ) * conj (z : ℂ) + a 1) /
    (a 2 * conj (z : ℂ) + ((-a 0 : ℝ) : ℂ)) = _ ↔ _
  rw [div_eq_iff hne, ofReal_neg, ← sub_eq_add_neg]

/-- The points that a mirror of the half-plane keeps. -/
private lemma gl_fixed {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1) (z : ℍ) :
    gl a h • z = z ↔
      a 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a 0 * z.re - a 1 = 0 := by
  rw [gl_smul, Complex.ext_iff]
  simp
  constructor
  · rintro ⟨h1, h2⟩
    linear_combination -h1
  · intro h1
    exact ⟨by linear_combination -h1, by ring⟩

private lemma half_swap (A B : ℍ) (hAB : A ≠ B) : ∃ m, IsMirror m ∧ m A = B ∧
    ∀ Z, dist Z A = dist Z B → m Z = Z := by
  obtain ⟨α, p, hp, rfl⟩ : ∃ α p, ∃ hp : 0 < p, A = ⟨⟨α, p⟩, hp⟩ :=
    ⟨A.re, A.im, A.im_pos, rfl⟩
  obtain ⟨β, r, hr, rfl⟩ : ∃ β r, ∃ hr : 0 < r, B = ⟨⟨β, r⟩, hr⟩ :=
    ⟨B.re, B.im, B.im_pos, rfl⟩
  have hD : 0 < r * p * ((α - β) ^ 2 + (p - r) ^ 2) := by
    refine mul_pos (mul_pos hr hp) ?_
    by_contra h
    have h1 : α - β = 0 := by nlinarith [sq_nonneg (α - β), sq_nonneg (p - r)]
    have h2 : p - r = 0 := by nlinarith [sq_nonneg (α - β), sq_nonneg (p - r)]
    refine hAB (UpperHalfPlane.ext (Complex.ext ?_ ?_))
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
  set k := (√(r * p * ((α - β) ^ 2 + (p - r) ^ 2)))⁻¹ with hk
  have hk2 : k ^ 2 * (r * p * ((α - β) ^ 2 + (p - r) ^ 2)) = 1 := by
    rw [hk, inv_pow, Real.sq_sqrt hD.le, inv_mul_cancel₀ hD.ne']
  have hu : (![k * (r * α - p * β),
      -(k * (r * (α ^ 2 + p ^ 2) - p * (β ^ 2 + r ^ 2))),
      k * (r - p)] : Fin 3 → ℝ) 0 ^ 2 +
      (![k * (r * α - p * β),
      -(k * (r * (α ^ 2 + p ^ 2) - p * (β ^ 2 + r ^ 2))),
      k * (r - p)] : Fin 3 → ℝ) 1 * (![k * (r * α - p * β),
      -(k * (r * (α ^ 2 + p ^ 2) - p * (β ^ 2 + r ^ 2))),
      k * (r - p)] : Fin 3 → ℝ) 2 = 1 := by
    simp only [Matrix.cons_val]
    linear_combination hk2
  refine ⟨_, normal_mirror ⟨hu, rfl⟩, ?_, fun Z hZ => ?_⟩
  · refine (gl_smul hu _ _).mpr (Complex.ext ?_ ?_)
    · simp [sq]; ring
    · simp [sq]; ring
  · refine (gl_fixed hu Z).mpr ?_
    have h1 := congrArg Real.cosh hZ
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at h1
    have hz := Z.im_pos
    change ((Z.re - α) ^ 2 + Z.im ^ 2 + p ^ 2) / (2 * Z.im * p) =
      ((Z.re - β) ^ 2 + Z.im ^ 2 + r ^ 2) / (2 * Z.im * r) at h1
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 : r * ((Z.re - α) ^ 2 + Z.im ^ 2 + p ^ 2) =
        p * ((Z.re - β) ^ 2 + Z.im ^ 2 + r ^ 2) := by
      refine mul_left_cancel₀ (mul_pos two_pos hz).ne' ?_
      linear_combination h1
    simp only [Matrix.cons_val]
    linear_combination k * h2

private lemma half_parity (a b : ℍ → ℍ) (ha : IsMirror a) (hb : IsMirror b) :
    ¬ IsMirror (b ∘ a) := by
  intro h
  obtain ⟨g, hg⟩ := Models.two_mirrors_iff.mp ⟨a, b, ha, hb, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := Models.mirror_ne_motion h g
  exact hz (hg z)

private lemma half_four (a b c d : ℍ → ℍ) (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (hd : IsMirror d) :
    ∃ m n, IsMirror m ∧ IsMirror n ∧ d ∘ c ∘ b ∘ a = n ∘ m := by
  obtain ⟨g, hg⟩ := Models.two_mirrors_iff.mp ⟨a, b, ha, hb, fun _ => rfl⟩
  obtain ⟨h, hh⟩ := Models.two_mirrors_iff.mp ⟨c, d, hc, hd, fun _ => rfl⟩
  obtain ⟨m, n, hm, hn, e⟩ := (Models.two_mirrors_iff
    (f := fun z => h • g • z)).mpr ⟨h * g, fun z => (mul_smul h g z).symm⟩
  refine ⟨m, n, hm, hn, funext fun z => ?_⟩
  change d (c (b (a z))) = n (m z)
  rw [hg, hh, e]

/-- The mirror `z ↦ -conj z` in the imaginary axis. -/
private lemma unit_J : (![-1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 +
    (![-1, 0, 0] : Fin 3 → ℝ) 1 * (![-1, 0, 0] : Fin 3 → ℝ) 2 = 1 := by simp

private lemma normal_J : HalfNormal ![-1, 0, 0] (fun z => gl _ unit_J • z) :=
  ⟨unit_J, rfl⟩

private lemma fixed_J (z : ℍ) : gl _ unit_J • z = z ↔ z.re = 0 := by
  rw [gl_fixed]; simp

private lemma half_line : ∃ (s : ℍ → ℍ) (γ : ℝ → ℍ),
    IsMirror s ∧ Isometry γ ∧ Set.range γ = axis s := by
  refine ⟨_, _, normal_mirror normal_J,
    UpperHalfPlane.isometry_vertical_line 0, ?_⟩
  ext z
  change _ ↔ gl _ unit_J • z = z
  rw [fixed_J]
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro h
    refine ⟨Real.log z.im, UpperHalfPlane.ext (Complex.ext h.symm ?_)⟩
    exact Real.exp_log z.im_pos

/-- Between two points of the imaginary axis there is no other point. -/
private lemma between_J {A B M : ℍ} (h : dist A M + dist M B = dist A B)
    (hA : A.re = 0) (hB : B.re = 0) : M.re = 0 := by
  have h1 := UpperHalfPlane.dist_log_im_le A M
  have h2 := UpperHalfPlane.dist_log_im_le M B
  have h3 := dist_triangle (Real.log A.im) (Real.log M.im) (Real.log B.im)
  rw [← UpperHalfPlane.dist_of_re_eq (hA.trans hB.symm)] at h3
  have h4 : dist A M = dist (Real.log A.im) (Real.log M.im) := by linarith
  let N : ℍ := ⟨⟨0, M.im⟩, M.im_pos⟩
  have h5 : dist A M = dist A N := by
    rw [h4]
    exact (UpperHalfPlane.dist_of_re_eq (show A.re = N.re from hA)).symm
  have h6 := congrArg Real.cosh h5
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at h6
  have hp := A.im_pos
  have hq := M.im_pos
  change ((A.re - M.re) ^ 2 + A.im ^ 2 + M.im ^ 2) / (2 * A.im * M.im) =
      ((A.re - 0) ^ 2 + A.im ^ 2 + M.im ^ 2) / (2 * A.im * M.im) at h6
  rw [div_left_inj₀ (by positivity), hA] at h6
  have h7 : M.re ^ 2 = 0 := by linear_combination h6
  exact pow_eq_zero_iff two_ne_zero |>.mp h7

private lemma half_between (A B M : ℍ) (h : dist A M + dist M B = dist A B)
    (l : ℍ → ℍ) (hl : IsMirror l) (hA : l A = A) (hB : l B = B) :
    l M = M := by
  obtain ⟨a, ha⟩ := normal_exists hl
  obtain ⟨n, hn, e⟩ : ∃ n, IsMirror n ∧
      n ∘ l ∘ n = fun z => gl _ unit_J • z := by
    rcases le_total 0 (halfNormals.B a ![-1, 0, 0]) with h0 | h0
    · exact halfNormals.swap (ε := -1) ha normal_J (.inr rfl) (by linarith)
    · exact halfNormals.swap (ε := 1) ha normal_J (.inl rfl) (by linarith)
  have hnn : ∀ z, n (n z) = z := by
    intro z
    by_contra hne
    obtain ⟨hi, -, p, q, hpq, np, nq⟩ := id hn
    exact half_parity n n hn hn ⟨hi.comp hi, ⟨z, hne⟩, p, q, hpq,
      by simp [np], by simp [nq]⟩
  have key : ∀ Z, l Z = Z ↔ (n Z).re = 0 := fun Z => by
    rw [← fixed_J, ← show n (l (n (n Z))) = gl _ unit_J • n Z from
      congrFun e (n Z), hnn]
    exact hn.1.injective.eq_iff.symm
  rw [key] at hA hB ⊢
  refine between_J ?_ hA hB
  rw [hn.1.dist_eq, hn.1.dist_eq, hn.1.dist_eq, h]

private theorem half_facts : Facts ℍ where
  swap := half_swap
  parity := half_parity
  four := half_four
  line := half_line
  between := half_between
  normals := ⟨halfNormals⟩

/-! ## Planes of another unit of length -/

section Similar

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma scale (e : X ≃ᵈ Y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, dist (e x) (e y) = r * dist x y :=
  ⟨Dilation.ratio e, Dilation.ratio_pos e, Dilation.dist_eq e⟩

/-- A similarity carries mirrors to mirrors. -/
private lemma carry {m : Y → Y} (hm : IsMirror m) (e : X ≃ᵈ Y) :
    IsMirror (e.symm ∘ m ∘ e) := by
  obtain ⟨r, r0, hr⟩ := scale e
  obtain ⟨hi, ⟨z, hz⟩, p, q, hpq, hp, hq⟩ := hm
  refine ⟨Isometry.of_dist_eq fun x y => ?_, ⟨e.symm z, fun h => hz ?_⟩,
    e.symm p, e.symm q, fun h => hpq (e.symm.injective h), ?_, ?_⟩
  · refine mul_left_cancel₀ r0.ne' ?_
    rw [← hr, ← hr]
    simp [hi.dist_eq]
  · simpa using h
  · simp [hp]
  · simp [hq]

private lemma carry_back {m : X → X} (hm : IsMirror m) (e : X ≃ᵈ Y) :
    IsMirror (e ∘ m ∘ e.symm) := by
  have := carry hm e.symm
  rwa [DilationEquiv.symm_symm] at this

private lemma back (e : X ≃ᵈ Y) (m : Y → Y) :
    e ∘ (e.symm ∘ m ∘ e) ∘ e.symm = m :=
  funext fun z => by simp

private lemma carry_iff {m : X → X} (e : X ≃ᵈ Y) :
    IsMirror (e ∘ m ∘ e.symm) ↔ IsMirror m := by
  refine ⟨fun h => ?_, fun h => carry_back h e⟩
  have := carry h e
  rwa [show e.symm ∘ (e ∘ m ∘ e.symm) ∘ e = m from funext fun z => by simp]
    at this

private noncomputable def Normals.carry (N : Normals Y) (e : X ≃ᵈ Y) :
    Normals X where
  B := N.B
  R a m := N.R a (e ∘ m ∘ e.symm)
  symm := N.symm
  unit h := N.unit h
  mirror h := (carry_iff e).mp (N.mirror h)
  normal h := N.normal (carry_back h e)
  exist h := by
    obtain ⟨m, hm⟩ := N.exist h
    exact ⟨e.symm ∘ m ∘ e, by rwa [back]⟩
  eq_iff {a b m n} ha hb := by
    rw [← N.eq_iff ha hb]
    refine ⟨fun h => by rw [h], fun h => funext fun z => ?_⟩
    have := congrFun h (e z)
    simpa using this
  refl {a b m n} ha hb := by
    have := N.refl ha hb
    rwa [show (e ∘ m ∘ e.symm) ∘ (e ∘ n ∘ e.symm) ∘ (e ∘ m ∘ e.symm) =
      e ∘ (m ∘ n ∘ m) ∘ e.symm from funext fun z => by simp] at this
  three {a b c m n k} ha hb hc := by
    rw [← N.three ha hb hc, ← carry_iff e]
    rw [show (e ∘ k ∘ e.symm) ∘ (e ∘ n ∘ e.symm) ∘ (e ∘ m ∘ e.symm) =
      e ∘ (k ∘ n ∘ m) ∘ e.symm from funext fun z => by simp]

private theorem Facts.carry (F : Facts Y) (e : X ≃ᵈ Y) : Facts X := by
  obtain ⟨r, r0, hr⟩ := scale e
  refine ⟨fun A B h => ?_, fun a b ha hb h => ?_,
    fun a b c d ha hb hc hd => ?_, ?_, fun A B M h l hl hA hB => ?_,
    F.normals.map fun N => N.carry e⟩
  · obtain ⟨m, hm, hA, hZ⟩ := F.swap (e A) (e B) fun h' => h (e.injective h')
    refine ⟨e.symm ∘ m ∘ e, Mirrors.carry hm e, by simp [hA], fun Z h' => ?_⟩
    simp [hZ (e Z) (by rw [hr, hr, h'])]
  · refine F.parity _ _ (carry_back ha e) (carry_back hb e) ?_
    rw [show (e ∘ b ∘ e.symm) ∘ (e ∘ a ∘ e.symm) = e ∘ (b ∘ a) ∘ e.symm from
      funext fun z => by simp]
    exact carry_back h e
  · obtain ⟨m, n, hm, hn, h⟩ := F.four _ _ _ _ (carry_back ha e)
      (carry_back hb e) (carry_back hc e) (carry_back hd e)
    refine ⟨_, _, Mirrors.carry hm e, Mirrors.carry hn e, funext fun z => ?_⟩
    have := congrArg e.symm (congrFun h (e z))
    simpa using this
  · obtain ⟨s, γ, hs, hγ, h⟩ := F.line
    refine ⟨_, fun t => e.symm (γ (r * t)), Mirrors.carry hs e,
      Isometry.of_dist_eq fun t u => ?_, ?_⟩
    · refine mul_left_cancel₀ r0.ne' ?_
      rw [← hr]
      simp only [DilationEquiv.apply_symm_apply, hγ.dist_eq, Real.dist_eq]
      rw [← mul_sub, abs_mul, abs_of_pos r0]
    · ext z
      have h1 : e z ∈ Set.range γ ↔ e z ∈ axis s := by rw [h]
      constructor
      · rintro ⟨t, rfl⟩
        have : γ (r * t) ∈ axis s := h ▸ Set.mem_range_self _
        change e.symm (s (e (e.symm (γ (r * t))))) = e.symm (γ (r * t))
        rw [DilationEquiv.apply_symm_apply, show s (γ (r * t)) = _ from this]
      · intro hz
        have hz' : e.symm (s (e z)) = z := hz
        obtain ⟨t, ht⟩ := h1.mpr (show s (e z) = e z by
          rw [← e.apply_symm_apply (s (e z)), hz'])
        refine ⟨r⁻¹ * t, ?_⟩
        change e.symm (γ (r * (r⁻¹ * t))) = z
        rw [mul_inv_cancel_left₀ r0.ne', ht, DilationEquiv.symm_apply_apply]
  · have := F.between (e A) (e B) (e M) (by rw [hr, hr, hr, ← mul_add, h])
      _ (carry_back hl e) (by simp [hA]) (by simp [hB])
    simpa using this

end Similar

variable {X : Type*} [MetricSpace X] [AbsolutePlane X]

private theorem facts : Facts X := by
  rcases AbsolutePlane.similar (X := X) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact euclid_facts.carry e
  · exact half_facts.carry e

/-! ## Mirrors and motions of an absolute plane -/

/-- **A mirror undoes itself** (§2; Lučić, Theorem 15.2). -/
theorem mirror_mirror {m : X → X} (hm : IsMirror m) (z : X) :
    m (m z) = z := by
  obtain ⟨hi, -, p, q, hpq, hp, hq⟩ := id hm
  by_contra hz
  exact facts.parity m m hm hm ⟨hi.comp hi, ⟨z, hz⟩, p, q, hpq,
    by simp [hp], by simp [hq]⟩

private theorem comp_ne_id {m n : X → X} (hn : IsMirror n) (hmn : m ≠ n) :
    ∃ z, (n ∘ m) z ≠ z := by
  by_contra! h
  exact hmn (funext fun z => by
    rw [← mirror_mirror hn (m z)]; exact congrArg n (h z))

private theorem eq_of_two {m n : X → X} (hm : IsMirror m) (hn : IsMirror n)
    {p q : X} (hpq : p ≠ q) (mp : m p = p) (mq : m q = q) (np : n p = p)
    (nq : n q = q) : m = n := by
  by_contra hmn
  exact facts.parity m n hm hn ⟨hn.1.comp hm.1, comp_ne_id hn hmn, p, q, hpq,
    by simp [mp, np], by simp [mq, nq]⟩

private theorem conj_mirror {a m : X → X} (ha : IsMirror a)
    (hm : IsMirror m) : IsMirror (m ∘ a ∘ m) := by
  have h := mirror_mirror hm
  obtain ⟨hi, ⟨z, hz⟩, p, q, hpq, hp, hq⟩ := ha
  refine ⟨hm.1.comp (hi.comp hm.1), ⟨m z, fun e => hz ?_⟩, m p, m q,
    fun e => hpq (hm.1.injective e), ?_, ?_⟩
  · simp only [Function.comp_apply, h] at e
    exact hm.1.injective e
  · simp [h, hp]
  · simp [h, hq]

/-- **The common points of two mirrors** (§2; Lučić, Theorem 15.6): the
product of two different mirrors keeps exactly the points that lie on both
axes. -/
theorem common_point {m n : X → X} (hm : IsMirror m) (hn : IsMirror n)
    (hmn : m ≠ n) (O : X) : n (m O) = O ↔ m O = O ∧ n O = O := by
  constructor
  · intro h
    have h1 : m O = n O := by rw [← mirror_mirror hn (m O), h]
    have h2 : m O = O := by
      by_contra hO
      exact facts.parity m n hm hn ⟨hn.1.comp hm.1, comp_ne_id hn hmn, O, m O,
        Ne.symm hO, h, by
          rw [Function.comp_apply, mirror_mirror hm, h1]⟩
    exact ⟨h2, by rw [← h1, h2]⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- A product of two mirrors. -/
private def Two (f : X → X) : Prop :=
  ∃ m n, IsMirror m ∧ IsMirror n ∧ f = n ∘ m

private theorem not_two {f m : X → X} (hf : Two f) (hm : IsMirror m) :
    ¬ Two (m ∘ f) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hf
  rintro ⟨c, d, hc, hd, h⟩
  obtain ⟨k, l, hk, hl, e⟩ := facts.four c a b m hc ha hb hm
  have : d = l ∘ k := by
    rw [← e]
    funext z
    have := congrFun h (c z)
    simp only [Function.comp_apply, mirror_mirror hc] at this ⊢
    exact this.symm
  exact facts.parity k l hk hl (this ▸ hd)

/-- **An indirect isometry with a fixed point is a mirror** (§2; Lučić,
Theorem 15.4): if the product of three mirrors keeps a point, it is one
mirror. -/
theorem three_with_point {a b c : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) {O : X} (hO : c (b (a O)) = O) :
    IsMirror (c ∘ b ∘ a) := by
  have hi : Isometry (c ∘ b ∘ a) := hc.1.comp (hb.1.comp ha.1)
  have h2 : Two (b ∘ a) := ⟨a, b, ha, hb, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : X, O ≠ q := by
    obtain ⟨-, ⟨z, hz⟩, -⟩ := ha
    by_cases h : O = z
    · exact ⟨a z, fun e => hz (e.symm.trans h)⟩
    · exact ⟨z, h⟩
  by_cases hf : (c ∘ b ∘ a) q = q
  · refine ⟨hi, ?_, O, q, hq, hO, hf⟩
    by_contra! h
    refine facts.parity a b ha hb ?_
    have : b ∘ a = c := funext fun z => by
      rw [← mirror_mirror hc ((b ∘ a) z)]
      exact congrArg c (h z)
    rwa [this]
  · obtain ⟨d, hd, hdq, hdZ⟩ := facts.swap _ _ (Ne.symm hf)
    have hdO : d O = O := hdZ O (by
      conv_rhs => rw [← show (c ∘ b ∘ a) O = O from hO]
      exact (hi.dist_eq _ _).symm)
    have hg : ∀ z, d (d ((c ∘ b ∘ a) z)) = (c ∘ b ∘ a) z :=
      fun z => mirror_mirror hd _
    by_cases h1 : ∃ z, (d ∘ c ∘ b ∘ a) z ≠ z
    · refine absurd ?_ (not_two h2 hc)
      refine ⟨d ∘ c ∘ b ∘ a, d, ⟨hd.1.comp hi, h1, O, q, hq, ?_, ?_⟩, hd, ?_⟩
      · change d ((c ∘ b ∘ a) O) = O
        rw [show (c ∘ b ∘ a) O = O from hO, hdO]
      · change d ((c ∘ b ∘ a) q) = q
        rw [← hdq, mirror_mirror hd]
      · exact funext fun z => (hg z).symm
    · push Not at h1
      have : c ∘ b ∘ a = d := funext fun z => by
        rw [← hg z]; exact congrArg d (h1 z)
      rwa [this]

/-- **At most three mirrors** (§2; Lučić, Theorem 15.10): every isometry of an
absolute plane is a product of at most three mirrors. -/
theorem at_most_three {f : X → X} (hf : Isometry f) :
    ∃ l : List (X → X), l.length ≤ 3 ∧ (∀ m ∈ l, IsMirror m) ∧
      f = product l := by
  obtain ⟨s, -, ⟨-, -, p, q, hpq, -, -⟩, -⟩ := facts (X := X).line
  -- an isometry that keeps two points
  have h0 : ∀ {g : X → X}, Isometry g → g p = p → g q = q →
      ∃ l : List (X → X), l.length ≤ 1 ∧ (∀ m ∈ l, IsMirror m) ∧
        g = product l := by
    intro g hg gp gq
    by_cases h : ∃ z, g z ≠ z
    · exact ⟨[g], le_rfl, by simpa using ⟨hg, h, p, q, hpq, gp, gq⟩, rfl⟩
    · push Not at h
      exact ⟨[], by simp, by simp, funext h⟩
  -- one more mirror brings a point back
  have step : ∀ {g : X → X} {r : X}, Isometry g → ∀ k : ℕ, g r ≠ r →
      (∀ d, IsMirror d → d r = g r →
        (∀ Z, dist Z r = dist Z (g r) → d Z = Z) →
        ∃ l : List (X → X), l.length ≤ k ∧ (∀ m ∈ l, IsMirror m) ∧
          d ∘ g = product l) →
      ∃ l : List (X → X), l.length ≤ k + 1 ∧ (∀ m ∈ l, IsMirror m) ∧
        g = product l := by
    intro g r hg k hr h
    obtain ⟨d, hd, hdr, hdZ⟩ := facts.swap _ _ (Ne.symm hr)
    obtain ⟨l, hl, hm, e⟩ := h d hd hdr hdZ
    refine ⟨d :: l, by simpa using hl, ?_, ?_⟩
    · simpa using ⟨hd, hm⟩
    · change g = d ∘ product l
      rw [← e]
      exact funext fun z => (mirror_mirror hd _).symm
  -- an isometry that keeps one point
  have h1 : ∀ {g : X → X}, Isometry g → g p = p →
      ∃ l : List (X → X), l.length ≤ 2 ∧ (∀ m ∈ l, IsMirror m) ∧
        g = product l := by
    intro g hg gp
    by_cases gq : g q = q
    · obtain ⟨l, hl, h⟩ := h0 hg gp gq
      exact ⟨l, by omega, h⟩
    · refine step hg 1 gq fun d hd hdq hdZ => ?_
      refine h0 (hd.1.comp hg) ?_ ?_
      · rw [Function.comp_apply, gp]
        refine hdZ p ?_
        conv_rhs => rw [← gp]
        exact (hg.dist_eq _ _).symm
      · rw [Function.comp_apply, ← hdq, mirror_mirror hd]
  by_cases fp : f p = p
  · obtain ⟨l, hl, h⟩ := h1 hf fp
    exact ⟨l, by omega, h⟩
  · refine step hf 2 fp fun d hd hdp _ => ?_
    refine h1 (hd.1.comp hf) ?_
    rw [Function.comp_apply, ← hdp, mirror_mirror hd]

/-- **Isometries are bijections** (§1): a map of an absolute plane that keeps
all distances maps the plane onto itself. -/
theorem isometry_bijective {f : X → X} (hf : Isometry f) :
    Function.Bijective f := by
  refine ⟨hf.injective, ?_⟩
  obtain ⟨l, -, hl, rfl⟩ := at_most_three hf
  clear hf
  induction l with
  | nil => exact Function.surjective_id
  | cons m l ih =>
    exact (Function.Involutive.surjective
      (mirror_mirror (hl m (by simp)))).comp
        (ih fun k hk => hl k (by simp [hk]))

/-- **An even number of mirrors makes a product of two** (§2): a product of
mirrors is a product of two mirrors exactly when their number is even. So the
isometries are of two kinds, direct and indirect. -/
theorem even_iff_two : ∀ {l : List (X → X)}, (∀ m ∈ l, IsMirror m) →
    (Even l.length ↔ ∃ m n, IsMirror m ∧ IsMirror n ∧ product l = n ∘ m)
  | [], _ => by
    obtain ⟨s, -, hs, -⟩ := facts (X := X).line
    refine ⟨fun _ => ⟨s, s, hs, hs, ?_⟩, fun _ => by simp⟩
    exact funext fun z => (mirror_mirror hs z).symm
  | [a], h => by
    have ha : IsMirror a := h a (by simp)
    refine ⟨fun h => by simp at h, ?_⟩
    rintro ⟨m, n, hm, hn, e⟩
    exact absurd (show IsMirror (n ∘ m) from e ▸ ha) (facts.parity m n hm hn)
  | a :: b :: l, h => by
    have ha : IsMirror a := h a (by simp)
    have hb : IsMirror b := h b (by simp)
    have ih := even_iff_two (l := l) fun m hm => h m (by simp [hm])
    have e : Even (a :: b :: l).length ↔ Even l.length := by
      simp [Nat.even_add_one]
    rw [e, ih]
    constructor
    · rintro ⟨m, n, hm, hn, e⟩
      obtain ⟨k, k', hk, hk', e'⟩ := facts.four m n b a hm hn hb ha
      exact ⟨k, k', hk, hk', by rw [← e', ← e]; rfl⟩
    · rintro ⟨m, n, hm, hn, e⟩
      obtain ⟨k, k', hk, hk', e'⟩ := facts.four m n a b hm hn ha hb
      refine ⟨k, k', hk, hk', ?_⟩
      rw [← e', ← e]
      funext z
      change product l z = b (a (a (b (product l z))))
      rw [mirror_mirror ha, mirror_mirror hb]

/-- **Direct and indirect isometries** (§2): every isometry of an absolute
plane is a product of two mirrors or of three, and never both. -/
theorem direct_or_indirect {f : X → X} (hf : Isometry f) :
    (∃ m n, IsMirror m ∧ IsMirror n ∧ f = n ∘ m) ↔
      ¬ ∃ a b c, IsMirror a ∧ IsMirror b ∧ IsMirror c ∧ f = c ∘ b ∘ a := by
  constructor
  · rintro ⟨m, n, hm, hn, rfl⟩ ⟨a, b, c, ha, hb, hc, h⟩
    refine not_two (f := b ∘ a) ⟨a, b, ha, hb, rfl⟩ hc ⟨m, n, hm, hn, h.symm⟩
  · intro h
    obtain ⟨l, hl, hm, rfl⟩ := at_most_three hf
    refine (even_iff_two hm).mp ?_
    by_contra ho
    match l, hl, hm with
    | [], _, _ => simp at ho
    | [a], _, hm =>
      have ha : IsMirror a := hm a (by simp)
      exact h ⟨a, a, a, ha, ha, ha, funext fun z =>
        (congrArg a (mirror_mirror ha z)).symm⟩
    | [a, b], _, _ => simp at ho
    | [a, b, c], _, hm => exact h ⟨c, b, a, hm c (by simp), hm b (by simp),
        hm a (by simp), rfl⟩

/-- **A direct isometry is told by two points** (§2): two products of two
mirrors that agree at two different points are equal. So there is one
translation along a line that carries `A` to `C`. -/
theorem motion_unique {a b c d : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (hd : IsMirror d) {P Q : X} (hPQ : P ≠ Q)
    (h1 : b (a P) = d (c P)) (h2 : b (a Q) = d (c Q)) : b ∘ a = d ∘ c := by
  obtain ⟨m, n, hm, hn, e⟩ := facts.four a b d c ha hb hd hc
  have e' : ∀ z, c (d (b (a z))) = n (m z) := congrFun e
  have k1 : n (m P) = P := by
    rw [← e', h1, mirror_mirror hd, mirror_mirror hc]
  have k2 : n (m Q) = Q := by
    rw [← e', h2, mirror_mirror hd, mirror_mirror hc]
  have hmn : m = n := by
    by_contra hmn
    obtain ⟨h3, h4⟩ := (common_point hm hn hmn P).mp k1
    obtain ⟨h5, h6⟩ := (common_point hm hn hmn Q).mp k2
    exact hmn (eq_of_two hm hn hPQ h3 h5 h4 h6)
  funext z
  have h3 := e' z
  rw [← hmn, mirror_mirror hm] at h3
  change b (a z) = d (c z)
  rw [← mirror_mirror hd (b (a z)), ← mirror_mirror hc (d (b (a z))), h3]

/-- **The perpendicular bisector** (§1; Lučić, Theorem 12.2): exactly one
mirror exchanges two given points, and its axis is the set of the points that
are equally far from both. -/
theorem bisector {A B : X} (h : A ≠ B) :
    (∃! m, IsMirror m ∧ m A = B) ∧
      ∀ m, IsMirror m → m A = B → axis m = {Z | dist Z A = dist Z B} := by
  have key : ∀ m, IsMirror m → m A = B → axis m = {Z | dist Z A = dist Z B} ∧
      ∀ n, IsMirror n → n A = B → n = m := by
    obtain ⟨d, hd, hA, hZ⟩ := facts.swap A B h
    have sub : ∀ n, IsMirror n → n A = B →
        axis n ⊆ {Z | dist Z A = dist Z B} := by
      intro n hn hnA Z hZ
      change dist Z A = dist Z B
      rw [← hnA]
      conv_rhs => rw [← show n Z = Z from hZ]
      exact (hn.1.dist_eq _ _).symm
    have eq : ∀ n, IsMirror n → n A = B → n = d := by
      intro n hn hnA
      obtain ⟨-, -, p, q, hpq, hp, hq⟩ := id hn
      exact eq_of_two hn hd hpq hp hq (hZ p (sub n hn hnA hp))
        (hZ q (sub n hn hnA hq))
    intro m hm hmA
    refine ⟨Set.Subset.antisymm (sub m hm hmA) fun Z hz => ?_, fun n hn hnA =>
      (eq n hn hnA).trans (eq m hm hmA).symm⟩
    rw [eq m hm hmA]
    exact hZ Z hz
  obtain ⟨m, hm, hA, -⟩ := facts.swap A B h
  exact ⟨⟨m, ⟨hm, hA⟩, fun n hn => (key m hm hA).2 n hn.1 hn.2⟩,
    fun m hm hA => (key m hm hA).1⟩

/-! ### The line through two points -/

omit [MetricSpace X] [AbsolutePlane X] in
private theorem on_axis {s : X → X} {γ : ℝ → X} (hr : Set.range γ = axis s)
    (t : ℝ) : s (γ t) = γ t :=
  (hr ▸ Set.mem_range_self t : γ t ∈ axis s)

omit [MetricSpace X] [AbsolutePlane X] in
private theorem on_line {s : X → X} {γ : ℝ → X} (hr : Set.range γ = axis s)
    {Z : X} (hZ : s Z = Z) : ∃ t, γ t = Z :=
  (hr ▸ hZ : Z ∈ Set.range γ)

/-- A mirror as an invertible isometry. -/
private def equiv {m : X → X} (hm : IsMirror m) : X ≃ᵢ X :=
  .mk' m m (mirror_mirror hm) hm.1

/-- **Segments can be moved** (§1): if two segments have the same length, an
isometry carries the first onto the second. -/
theorem move_segment {P Q A B : X} (h : dist P Q = dist A B) :
    ∃ e : X ≃ᵢ X, e P = A ∧ e Q = B := by
  obtain ⟨e, he⟩ : ∃ e : X ≃ᵢ X, e P = A := by
    by_cases hP : P = A
    · exact ⟨.refl X, hP⟩
    · obtain ⟨m, hm, hA, -⟩ := facts.swap P A hP
      exact ⟨equiv hm, hA⟩
  by_cases hQ : e Q = B
  · exact ⟨e, he, hQ⟩
  · obtain ⟨m, hm, hB, hZ⟩ := facts.swap _ _ hQ
    refine ⟨e.trans (equiv hm), ?_, hB⟩
    change m (e P) = A
    rw [he]
    refine hZ A ?_
    rw [← h, ← he, e.dist_eq]

/-- **Isometries move mirrors** (§2; Lučić, Theorem 15.7): `J S J⁻¹` is a
mirror, and its axis is the image of the axis of `S`. -/
theorem moved_mirror {Y : Type*} [MetricSpace Y] {m : Y → Y}
    (hm : IsMirror m) (J : Y ≃ᵢ Y) :
    IsMirror (J ∘ m ∘ J.symm) ∧ axis (J ∘ m ∘ J.symm) = J '' axis m := by
  obtain ⟨hi, ⟨z, hz⟩, p, q, hpq, hp, hq⟩ := hm
  refine ⟨⟨J.isometry.comp (hi.comp J.symm.isometry), ⟨J z, ?_⟩, J p, J q,
    fun e => hpq (J.injective e), by simp [hp], by simp [hq]⟩, ?_⟩
  · simpa using hz
  · ext w
    constructor
    · intro hw
      refine ⟨J.symm w, ?_, by simp⟩
      change m (J.symm w) = J.symm w
      rw [← J.injective.eq_iff, J.apply_symm_apply]
      exact hw
    · rintro ⟨v, hv, rfl⟩
      change J (m (J.symm (J v))) = J v
      rw [J.symm_apply_apply, show m v = v from hv]

private theorem line_through (A B : X) :
    ∃ (s : X → X) (γ : ℝ → X), IsMirror s ∧ Isometry γ ∧
      Set.range γ = axis s ∧ γ 0 = A ∧ γ (dist A B) = B := by
  obtain ⟨s, γ, hs, hγ, hr⟩ := facts (X := X).line
  obtain ⟨e, e0, e1⟩ := move_segment (P := γ 0) (Q := γ (dist A B)) (A := A)
    (B := B) (by rw [hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg])
  obtain ⟨h1, h2⟩ := moved_mirror hs e
  exact ⟨_, e ∘ γ, h1, e.isometry.comp hγ, by
    rw [h2, Set.range_comp, hr], e0, e1⟩

/-- **Three points not on one line hold an isometry** (§2; Lučić, Theorem
10.13): an isometry that keeps them is the identity. -/
theorem rigid {f : X → X} (hf : Isometry f) {A B C : X}
    (tri : Triangle A B C) (hA : f A = A) (hB : f B = B) (hC : f C = C) :
    f = id := by
  by_contra h
  have hne : ∃ z, f z ≠ z := by
    by_contra! h'
    exact h (funext h')
  have hAB : A ≠ B := by
    rintro rfl
    by_cases hAC : A = C
    · obtain ⟨n, γ, hn, -, hr, h1, -⟩ := line_through A A
      have h2 : n A = A := by rw [← h1]; exact on_axis hr 0
      exact tri ⟨n, hn, h2, h2, hAC ▸ h2⟩
    · exact tri ⟨f, ⟨hf, hne, A, C, hAC, hA, hC⟩, hA, hA, hC⟩
  exact tri ⟨f, ⟨hf, hne, A, B, hAB, hA, hB⟩, hA, hB, hC⟩

/-- **One mirror through two points** (§2; Lučić, §15): exactly one mirror
keeps two given points. -/
theorem one_mirror {A B : X} (h : A ≠ B) :
    ∃! m, IsMirror m ∧ m A = A ∧ m B = B := by
  obtain ⟨s, γ, hs, -, hr, h0, h1⟩ := line_through A B
  have hA : s A = A := h0 ▸ on_axis hr 0
  have hB : s B = B := by rw [← h1]; exact on_axis hr _
  exact ⟨s, ⟨hs, hA, hB⟩, fun n hn => eq_of_two hn.1 hs h hn.2.1 hn.2.2 hA hB⟩

/-- **The axis of a mirror is a line** (§2): a copy of the real line, with its
distances. -/
theorem axis_line {s : X → X} (hs : IsMirror s) :
    ∃ γ : ℝ → X, Isometry γ ∧ Set.range γ = axis s := by
  obtain ⟨-, -, p, q, hpq, hp, hq⟩ := id hs
  obtain ⟨n, γ, hn, hγ, hr, h0, h1⟩ := line_through p q
  refine ⟨γ, hγ, hr.trans (congrArg axis (eq_of_two hn hs hpq ?_ ?_ hp hq))⟩
  · rw [← h0]; exact on_axis hr 0
  · rw [← h1]; exact on_axis hr _

/-- **A mirror is told by its axis** (§2). -/
theorem axis_injective {m n : X → X} (hm : IsMirror m) (hn : IsMirror n) :
    axis m = axis n ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨-, -, p, q, hpq, hp, hq⟩ := id hm
  exact eq_of_two hm hn hpq hp hq (h ▸ hp : p ∈ axis n) (h ▸ hq : q ∈ axis n)

/-- **One mirror carries a line to a line** (§2; Lučić, Theorem 15.7): `S_m`
carries the axis of `a` onto the axis of `c` exactly when `S_m S_a S_m = S_c`.
-/
theorem carries_iff {a c m : X → X} (ha : IsMirror a) (hc : IsMirror c)
    (hm : IsMirror m) : m '' axis a = axis c ↔ m ∘ a ∘ m = c := by
  have h := (moved_mirror ha (equiv hm)).2
  change axis (m ∘ a ∘ m) = m '' axis a at h
  rw [← h, axis_injective (conj_mirror ha hm) hc]

/-! ### The axioms of congruence -/

/-- **The ray** from `A` through `B` (§1), told by distances: the points of
the segment `A B` and the points beyond `B`. -/
def ray {Y : Type*} [MetricSpace Y] (A B : Y) : Set Y :=
  {Z | dist A Z + dist Z B = dist A B ∨ dist A B + dist B Z = dist A Z}

/-- Some line passes through any two points. -/
private theorem some_line (P Q : X) :
    ∃ s : X → X, IsMirror s ∧ s P = P ∧ s Q = Q := by
  obtain ⟨s, γ, hs, -, hr, h0, h1⟩ := line_through P Q
  exact ⟨s, hs, by rw [← h0]; exact on_axis hr 0,
    by rw [← h1]; exact on_axis hr _⟩

/-- Three points that do not lie on one line are different. -/
private theorem tri_ne {A B C : X} (tri : Triangle A B C) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · obtain ⟨s, hs, h1, h2⟩ := some_line A C
    exact tri ⟨s, hs, h1, h1, h2⟩
  · obtain ⟨s, hs, h1, h2⟩ := some_line A B
    exact tri ⟨s, hs, h1, h2, h1⟩
  · obtain ⟨s, hs, h1, h2⟩ := some_line A B
    exact tri ⟨s, hs, h1, h2, h2⟩

/-- A ray lies on its line. -/
private theorem on_ray {A B Z : X} (h : A ≠ B) (hZ : Z ∈ ray A B)
    {s : X → X} (hs : IsMirror s) (sA : s A = A) (sB : s B = B) :
    s Z = Z := by
  rcases hZ with hZ | hZ
  · exact facts.between A B Z hZ s hs sA sB
  · -- the line through `A` and `Z` contains `B`
    obtain ⟨n, hn, nA, nZ⟩ := some_line A Z
    rw [← eq_of_two hn hs h nA (facts.between A Z B hZ n hn nA nZ) sA sB]
    exact nZ

/-- A ray, walked at unit speed. -/
private theorem ray_line {A B : X} (h : A ≠ B) :
    ∃ (s : X → X) (γ : ℝ → X), IsMirror s ∧ Isometry γ ∧
      Set.range γ = axis s ∧ γ 0 = A ∧ γ (dist A B) = B ∧
      (∀ t, 0 ≤ t → dist A (γ t) = t) ∧
      ∀ Z, Z ∈ ray A B ↔ ∃ t, 0 ≤ t ∧ γ t = Z := by
  obtain ⟨s, γ, hs, hγ, hr, h0, h1⟩ := line_through A B
  have d0 : 0 < dist A B := dist_pos.mpr h
  have hA : ∀ t, dist A (γ t) = |t| := fun t => by
    rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  have hB : ∀ t, dist (γ t) B = |t - dist A B| := fun t => by
    conv_lhs => rw [← h1]
    rw [hγ.dist_eq, Real.dist_eq]
  refine ⟨s, γ, hs, hγ, hr, h0, h1, fun t ht => by rw [hA, abs_of_nonneg ht],
    fun Z => ⟨fun hZ => ?_, ?_⟩⟩
  · have sA : s A = A := by rw [← h0]; exact on_axis hr 0
    have sB : s B = B := by rw [← h1]; exact on_axis hr _
    obtain ⟨t, rfl⟩ := on_line hr (on_ray h hZ hs sA sB)
    refine ⟨t, ?_, rfl⟩
    by_contra! ht
    rcases hZ with hZ | hZ
    · rw [hA, hB, abs_of_neg ht, abs_of_neg (by linarith)] at hZ
      linarith
    · rw [dist_comm B, hA, hB, abs_of_neg ht, abs_of_neg (by linarith)] at hZ
      linarith
  · rintro ⟨t, ht, rfl⟩
    change _ ∨ _
    rw [dist_comm B, hA, hB, abs_of_nonneg ht]
    rcases le_total t (dist A B) with h2 | h2
    · left; rw [abs_of_nonpos (by linarith)]; ring
    · right; rw [abs_of_nonneg (by linarith)]; ring

/-- **A segment is laid off on a ray** (§1, axiom III5; Lučić, Theorem 10.2):
on the ray from `C` through `P` there is exactly one point `D` with
`C D = A B`. -/
theorem segment_transport {C P : X} (h : C ≠ P) (A B : X) :
    ∃! D, D ∈ ray C P ∧ dist C D = dist A B := by
  obtain ⟨s, γ, -, -, -, -, -, hd, hray⟩ := ray_line h
  refine ⟨γ (dist A B), ⟨(hray _).mpr ⟨_, dist_nonneg, rfl⟩,
    hd _ dist_nonneg⟩, ?_⟩
  rintro D ⟨hD, e⟩
  obtain ⟨t, ht, rfl⟩ := (hray D).mp hD
  rw [← e, hd t ht]

/-- Two points of a ray at one distance from its start are equal. -/
private theorem ray_unique {A B Z W : X} (h : A ≠ B) (hZ : Z ∈ ray A B)
    (hW : W ∈ ray A B) (e : dist A Z = dist A W) : Z = W :=
  (segment_transport h A W).unique ⟨hZ, e⟩ ⟨hW, rfl⟩

omit [AbsolutePlane X] in
private theorem mem_ray (A B : X) : B ∈ ray A B := .inl (by simp)

omit [AbsolutePlane X] in
/-- An isometry carries rays to rays. -/
private theorem image_ray (e : X ≃ᵢ X) (A B : X) :
    e '' ray A B = ray (e A) (e B) := by
  ext Z
  obtain ⟨W, rfl⟩ := e.surjective Z
  rw [e.injective.mem_set_image]
  change (_ ∨ _) ↔ (_ ∨ _)
  simp only [e.dist_eq]

/-- A ray is told by any of its points. -/
private theorem ray_eq {A B C : X} (h : A ≠ B) (hC : C ∈ ray A B)
    (h' : A ≠ C) : ray A C = ray A B := by
  obtain ⟨s, γ, hs, hγ, hr, h0, -, hd, hray⟩ := ray_line h
  obtain ⟨t, ht, rfl⟩ := (hray C).mp hC
  have hA : ∀ u, dist A (γ u) = |u| := fun u => by
    rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  have t0 : 0 < t := lt_of_le_of_ne ht fun e => h' (by rw [← e, h0])
  have sA : s A = A := by rw [← h0]; exact on_axis hr 0
  ext Z
  rw [hray]
  constructor
  · intro hZ
    obtain ⟨u, rfl⟩ := on_line hr (on_ray h' hZ hs sA (on_axis hr t))
    refine ⟨u, ?_, rfl⟩
    by_contra! hu
    rcases hZ with hZ | hZ
    · rw [hA, hA, hγ.dist_eq, Real.dist_eq, abs_of_neg hu, abs_of_pos t0,
        abs_of_neg (by linarith)] at hZ
      linarith
    · rw [hA, hA, hγ.dist_eq, Real.dist_eq, abs_of_neg hu, abs_of_pos t0,
        abs_of_pos (by linarith)] at hZ
      linarith
  · rintro ⟨u, hu, rfl⟩
    change _ ∨ _
    rw [hA, hA, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg hu, abs_of_pos t0]
    rcases le_total u t with h2 | h2
    · left; rw [abs_of_nonpos (by linarith)]; ring
    · right; rw [abs_of_nonpos (by linarith)]; ring

/-- **A triangle is rigid** (§1, axiom III6). Let `A B C` be a triangle and
`A B = A' B'`; let `s` be the line `A' B'` and `P` a point outside it. In the
half-plane of `P`, where the points are nearer to `P` than to its mirror
image, there is exactly one point `C'` with `A C = A' C'` and `B C = B' C'`.
-/
theorem triangle_rigid {A B C A' B' P : X} (tri : Triangle A B C)
    (h : dist A B = dist A' B') {s : X → X} (hs : IsMirror s)
    (hA' : s A' = A') (hB' : s B' = B') (hP : s P ≠ P) :
    ∃! C', dist C' P < dist C' (s P) ∧
      dist A C = dist A' C' ∧ dist B C = dist B' C' := by
  obtain ⟨e, eA, eB⟩ := move_segment h
  have hAB : A' ≠ B' := fun e1 => (tri_ne tri).1 (dist_eq_zero.mp (by
    rw [h, e1, dist_self]))
  have d1 : dist A' (e C) = dist A C := by rw [← eA, e.dist_eq]
  have d2 : dist B' (e C) = dist B C := by rw [← eB, e.dist_eq]
  have f1 : ∀ Z, dist (s Z) P = dist Z (s P) := fun Z => by
    rw [← hs.1.dist_eq (s Z), mirror_mirror hs]
  have f2 : ∀ Z, dist (s Z) (s P) = dist Z P := fun Z => hs.1.dist_eq _ _
  -- the image of `C` lies outside the line `s`
  have back : ∀ {Q Q' : X}, e Q = Q' → s Q' = Q' → e.symm (s (e Q)) = Q :=
    fun h1 h2 => by rw [h1, h2, ← h1, e.symm_apply_apply]
  have sC : s (e C) ≠ e C := fun h1 => tri ⟨e.symm ∘ s ∘ e, by
    simpa using (moved_mirror hs e.symm).1, back eA hA', back eB hB',
    back rfl h1⟩
  have two : ∀ Z, dist A C = dist A' Z → dist B C = dist B' Z →
      Z = e C ∨ Z = s (e C) := by
    intro Z h1 h2
    by_cases hZ : Z = e C
    · exact .inl hZ
    · right
      obtain ⟨m, hm, hmZ, hm0⟩ := facts.swap (e C) Z (Ne.symm hZ)
      rw [← hmZ, eq_of_two hm hs hAB (hm0 A' (by rw [d1, h1]))
        (hm0 B' (by rw [d2, h2])) hA' hB']
  rcases lt_trichotomy (dist (e C) P) (dist (e C) (s P)) with h1 | h1 | h1
  · refine ⟨e C, ⟨h1, d1.symm, d2.symm⟩, ?_⟩
    rintro Z ⟨h2, h3, h4⟩
    rcases two Z h3 h4 with rfl | rfl
    · rfl
    · rw [f1, f2] at h2
      exact absurd h2 h1.not_gt
  · exact absurd ((Set.ext_iff.mp ((bisector hP.symm).2 s hs rfl) _).mpr h1)
      sC
  · refine ⟨s (e C), ⟨by rw [f1, f2]; exact h1, ?_, ?_⟩, ?_⟩
    · rw [← d1]
      conv_rhs => rw [← hA']
      exact (hs.1.dist_eq _ _).symm
    · rw [← d2]
      conv_rhs => rw [← hB']
      exact (hs.1.dist_eq _ _).symm
    · rintro Z ⟨h2, h3, h4⟩
      rcases two Z h3 h4 with rfl | rfl
      · exact absurd h2 h1.not_gt
      · rfl

/-- **Side, side, side** (§1; Lučić, Theorems 10.13 and 11.15): an isometry
carries `A`, `B`, `C` to `A'`, `B'`, `C'` exactly when the sides are equal;
and if the three points do not lie on one line, there is no other. -/
theorem side_side_side {A B C A' B' C' : X} :
    ((∃ e : X ≃ᵢ X, e A = A' ∧ e B = B' ∧ e C = C') ↔
      dist A B = dist A' B' ∧ dist B C = dist B' C' ∧
        dist C A = dist C' A') ∧
    (Triangle A B C →
      ∀ e f : X ≃ᵢ X, e A = f A → e B = f B → e C = f C → e = f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    exact ⟨(e.dist_eq _ _).symm, (e.dist_eq _ _).symm, (e.dist_eq _ _).symm⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨e, eA, eB⟩ := move_segment h1
    by_cases hC : e C = C'
    · exact ⟨e, eA, eB, hC⟩
    · obtain ⟨m, hm, hmC, hZ⟩ := facts.swap _ _ hC
      refine ⟨e.trans (equiv hm), ?_, ?_, hmC⟩
      · change m (e A) = A'
        rw [eA]
        refine hZ A' ?_
        rw [dist_comm A' C', ← h3, dist_comm C A, ← e.dist_eq A C, eA]
      · change m (e B) = B'
        rw [eB]
        refine hZ B' ?_
        rw [← h2, ← e.dist_eq B C, eB]
  · intro tri e f h1 h2 h3
    have h4 := rigid (e.trans f.symm).isometry tri (by simp [h1])
      (by simp [h2]) (by simp [h3])
    ext z
    have h5 : f.symm (e z) = z := congrFun h4 z
    rw [← f.apply_symm_apply (e z), h5]

/-- **The axiom of five segments** (§1, axiom III7). The triangles `A B C` and
`A' B' C'` have equal sides, `D` lies on the ray from `B` through `C` and `D'`
on the ray from `B'` through `C'`, and `B D = B' D'`. Then `A D = A' D'`. -/
theorem five_segments {A B C D A' B' C' D' : X} (hBC : B ≠ C)
    (h1 : dist A B = dist A' B') (h2 : dist B C = dist B' C')
    (h3 : dist C A = dist C' A') (hD : D ∈ ray B C) (hD' : D' ∈ ray B' C')
    (h : dist B D = dist B' D') : dist A D = dist A' D' := by
  obtain ⟨e, eA, eB, eC⟩ := side_side_side.1.mpr ⟨h1, h2, h3⟩
  have hBC' : B' ≠ C' := fun e1 => hBC (dist_eq_zero.mp (by
    rw [h2, e1, dist_self]))
  have hD1 : e D ∈ ray B' C' := by
    rw [← eB, ← eC, ← image_ray]
    exact ⟨D, hD, rfl⟩
  have hD2 : e D = D' := ray_unique hBC' hD1 hD' (by
    rw [← h, ← e.dist_eq B D, eB])
  rw [← hD2, ← eA, e.dist_eq]

/-- **The chord test for angles** (§1; Lučić, Theorem 11.3). On the legs of
two angles cut off `O P = O' P'` and `O Q = O' Q'`. An isometry carries the
first angle onto the second, leg onto leg, exactly when the chords are equal,
`P Q = P' Q'`. -/
theorem chord_test {O P Q O' P' Q' : X} (hP : O ≠ P) (hQ : O ≠ Q)
    (h1 : dist O P = dist O' P') (h2 : dist O Q = dist O' Q') :
    (∃ e : X ≃ᵢ X, e O = O' ∧ e '' ray O P = ray O' P' ∧
      e '' ray O Q = ray O' Q') ↔ dist P Q = dist P' Q' := by
  constructor
  · rintro ⟨e, eO, hp, hq⟩
    have key : ∀ {R R' : X}, O ≠ R → dist O R = dist O' R' →
        e '' ray O R = ray O' R' → e R = R' := by
      intro R R' hR h3 h4
      have hR' : O' ≠ R' := fun e1 => hR (dist_eq_zero.mp (by
        rw [h3, e1, dist_self]))
      refine ray_unique hR' (h4 ▸ ⟨R, mem_ray O R, rfl⟩) (mem_ray O' R') ?_
      rw [← h3, ← e.dist_eq O R, eO]
    rw [← key hP h1 hp, ← key hQ h2 hq, e.dist_eq]
  · intro h
    obtain ⟨e, eO, eP, eQ⟩ := side_side_side.1.mpr
      ⟨h1, h, (dist_comm Q O).trans (h2.trans (dist_comm O' Q'))⟩
    exact ⟨e, eO, by rw [image_ray, eO, eP], by rw [image_ray, eO, eQ]⟩

/-! ### Perpendicular mirrors -/

private theorem comm_iff {m n : X → X} (hm : IsMirror m) :
    m ∘ n = n ∘ m ↔ m ∘ n ∘ m = n := by
  constructor <;> intro h <;> funext z <;>
    simpa only [Function.comp_apply, mirror_mirror hm] using congrFun h (m z)

/-- **Two mirrors commute exactly when they are equal or perpendicular** (§2;
Lučić, Theorem 15.8): two different mirrors commute exactly when each of
them carries the axis of the other onto itself. -/
theorem perp_iff {m n : X → X} (hm : IsMirror m) (hn : IsMirror n) :
    Perp m n ↔ m ≠ n ∧ m '' axis n = axis n := by
  rw [carries_iff hn hn hm, Perp, comm_iff hm]

omit [MetricSpace X] [AbsolutePlane X] in
private theorem Perp.symm {m n : X → X} (h : Perp m n) : Perp n m :=
  ⟨h.1.symm, h.2.symm⟩

/-- A mirror perpendicular to a line turns the line over about one point. -/
private theorem perp_act {n s : X → X} (hn : IsMirror n) (hs : IsMirror s)
    (h : Perp n s) {γ : ℝ → X} (hγ : Isometry γ)
    (hr : Set.range γ = axis s) : ∃ a, ∀ t, n (γ t) = γ (2 * a - t) := by
  have hax := on_axis hr
  have hmem : ∀ t, ∃ u, γ u = n (γ t) := fun t => by
    have := congrFun h.2 (γ t)
    simp only [Function.comp_apply, hax] at this
    exact on_line hr this.symm
  choose φ hφ using hmem
  have hd : ∀ t u, |φ t - φ u| = |t - u| := fun t u => by
    rw [← Real.dist_eq, ← Real.dist_eq, ← hγ.dist_eq, hφ, hφ, hn.1.dist_eq,
      hγ.dist_eq]
  have hinv : ∀ t, φ (φ t) = t := fun t => hγ.injective (by
    rw [hφ, hφ, mirror_mirror hn])
  -- a second fixed point is too many
  have two : ∀ t u, t ≠ u → φ t = t → φ u ≠ u := fun t u htu h1 h2 => h.1
    (eq_of_two hn hs (fun e => htu (hγ.injective e)) (by rw [← hφ, h1])
      (by rw [← hφ, h2]) (hax t) (hax u))
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ t := by
    by_contra! hall
    exact two 0 1 zero_ne_one (hall 0) (hall 1)
  set a := (t + φ t) / 2 with ha
  have fa : φ a = a := by
    have h1 := hd a t
    have h2 := hd a (φ t)
    rw [hinv] at h2
    rcases abs_cases (φ a - φ t) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases abs_cases (a - t) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rcases abs_cases (φ a - t) with ⟨e3, -⟩ | ⟨e3, -⟩ <;>
    rcases abs_cases (a - φ t) with ⟨e4, -⟩ | ⟨e4, -⟩ <;>
    rw [e1, e2] at h1 <;> rw [e3, e4] at h2 <;>
    linarith
  refine ⟨a, fun u => ?_⟩
  rw [← hφ]
  congr 1
  have h1 := hd u a
  rw [fa] at h1
  rcases abs_eq_abs.mp h1 with h2 | h2
  · have h3 : φ u = u := by linarith
    by_cases hu : a = u
    · rw [← hu, fa]; ring
    · exact absurd h3 (two a u hu fa)
  · linarith

/-- **Perpendicular lines meet** (§1): the axes of two perpendicular mirrors
have exactly one common point. -/
theorem perp_meet {n s : X → X} (hn : IsMirror n) (hs : IsMirror s)
    (h : Perp n s) : ∃! O, n O = O ∧ s O = O := by
  obtain ⟨γ, hγ, hr⟩ := axis_line hs
  obtain ⟨a, ha⟩ := perp_act hn hs h hγ hr
  refine ⟨γ a, ⟨by rw [ha]; ring_nf, on_axis hr a⟩, ?_⟩
  rintro Q ⟨h1, h2⟩
  obtain ⟨t, rfl⟩ := on_line hr h2
  rw [ha] at h1
  have := hγ.injective h1
  rw [show t = a by linarith]

/-- **The right angle** (§1 and §2). Perpendicular mirrors are perpendicular
lines in the sense of the book: an angle is right when it is congruent to its
neighbour. The lines of `m` and `n` meet at `O`; the points `A`, `A'` of the
first lie on both sides of `O` at one distance, and `B` is a point of the
second. The lines are perpendicular exactly when `B A = B A'`. -/
theorem right_angle {m n : X → X} (hm : IsMirror m) (hn : IsMirror n)
    (hmn : m ≠ n) {O A A' B : X} (hO : m O = O ∧ n O = O) (hA : m A = A)
    (hA' : m A' = A') (hAA : A ≠ A') (hd : dist A O = dist A' O)
    (hB : n B = B) (hBO : B ≠ O) :
    Perp m n ↔ dist B A = dist B A' := by
  constructor
  · intro h
    obtain ⟨γ, hγ, hr⟩ := axis_line hm
    obtain ⟨a, ha⟩ := perp_act hn hm h.symm hγ hr
    obtain ⟨o, rfl⟩ := on_line hr hO.1
    obtain ⟨t, rfl⟩ := on_line hr hA
    obtain ⟨u, rfl⟩ := on_line hr hA'
    have h1 := hO.2
    rw [ha] at h1
    have h2 := hγ.injective h1
    rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have h3 : u = 2 * a - t := by
      rcases abs_eq_abs.mp hd with h3 | h3
      · exact absurd (by rw [show t = u by linarith]) hAA
      · linarith
    rw [h3, ← ha]
    conv_rhs => rw [← hB]
    exact (hn.1.dist_eq _ _).symm
  · intro h
    obtain ⟨k, hk, hkA, hZ⟩ := facts.swap A A' hAA
    have hkn : k = n := eq_of_two hk hn hBO (hZ B h)
      (hZ O (by rw [dist_comm, hd, dist_comm])) hB hO.2
    rw [hkn] at hkA
    have hkA' : n A' = A := by rw [← hkA, mirror_mirror hn]
    refine Perp.symm ⟨hmn.symm, (comm_iff hn).mpr ?_⟩
    refine eq_of_two (conj_mirror hm hn) hm hAA ?_ ?_ hA hA'
    · simp only [Function.comp_apply, hkA, hA', hkA']
    · simp only [Function.comp_apply, hkA', hA, hkA]

/-- **Two mirrors with a common perpendicular make a translation** (§2, the
Reference Point; Lučić, §15). Let `γ` be the common perpendicular `s`, walked
at unit speed; let `a`, `b` be the places where the mirrors `m`, `n` cross it.
Then the product, first `m`, then `n`, carries every `γ t` to
`γ (t + 2 (b - a))`. -/
theorem translation {m n s : X → X} (hm : IsMirror m) (hn : IsMirror n)
    (hs : IsMirror s) (hms : Perp m s) (hns : Perp n s) {γ : ℝ → X}
    (hγ : Isometry γ) (hr : Set.range γ = axis s) {a b : ℝ}
    (ha : m (γ a) = γ a) (hb : n (γ b) = γ b) (t : ℝ) :
    n (m (γ t)) = γ (t + 2 * (b - a)) := by
  obtain ⟨a', h1⟩ := perp_act hm hs hms hγ hr
  obtain ⟨b', h2⟩ := perp_act hn hs hns hγ hr
  rw [h1] at ha ⊢
  rw [h2] at hb ⊢
  have e1 := hγ.injective ha
  have e2 := hγ.injective hb
  congr 1
  linarith

/-- **`B` is the midpoint of `A C`** (§2, the Reference Point). The mirrors
`m` and `n` are perpendicular to the line `s` at `A` and at `B`. Their product
carries `A` to `C = S_n(A)`, `B` is the midpoint of `A C`, the line `s` stays,
and each of its points moves by `2 A B`. -/
theorem translation_points {m n s : X → X} (hm : IsMirror m) (hn : IsMirror n)
    (hs : IsMirror s) (hms : Perp m s) (hns : Perp n s) {A B : X}
    (hA : m A = A ∧ s A = A) (hB : n B = B ∧ s B = B) :
    n (m A) = n A ∧
    (dist A B = dist B (n A) ∧ dist A (n A) = 2 * dist A B) ∧
    ∀ Z, s Z = Z →
      s (n (m Z)) = n (m Z) ∧ dist Z (n (m Z)) = 2 * dist A B := by
  obtain ⟨γ, hγ, hr⟩ := axis_line hs
  obtain ⟨a, rfl⟩ := on_line hr hA.2
  obtain ⟨b, rfl⟩ := on_line hr hB.2
  have T := translation hm hn hs hms hns hγ hr hA.1 hB.1
  have hd : ∀ t, dist (γ t) (n (m (γ t))) = 2 * dist (γ a) (γ b) :=
    fun t => by
    rw [T, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      show t - (t + 2 * (b - a)) = 2 * (a - b) by ring, abs_mul, abs_two]
  have e : n (m (γ a)) = n (γ a) := by rw [hA.1]
  refine ⟨e, ⟨?_, by rw [← e]; exact hd a⟩, fun Z hZ => ?_⟩
  · conv_rhs => rw [← hB.1]
    rw [hn.1.dist_eq, dist_comm]
  · obtain ⟨t, rfl⟩ := on_line hr hZ
    exact ⟨by rw [T]; exact on_axis hr _, hd t⟩

/-- **One perpendicular through a point** (§1): through every point there is
exactly one line perpendicular to a given line. -/
theorem one_perp {s : X → X} (hs : IsMirror s) (A : X) :
    ∃! n, IsMirror n ∧ Perp n s ∧ n A = A := by
  by_cases hA : s A = A
  · obtain ⟨γ, hγ, hr⟩ := axis_line hs
    obtain ⟨t, rfl⟩ := on_line hr hA
    have hax := on_axis hr
    have hne : γ (t - 1) ≠ γ (t + 1) := fun e => by
      have := hγ.injective e
      linarith
    obtain ⟨n, hn, h1, hZ⟩ := facts.swap _ _ hne
    have h2 : n (γ (t + 1)) = γ (t - 1) := by rw [← h1, mirror_mirror hn]
    refine ⟨n, ⟨hn, ⟨fun e => hne ?_, (comm_iff hn).mpr ?_⟩, hZ _ ?_⟩, ?_⟩
    · rw [← h1, e, hax]
    · exact eq_of_two (conj_mirror hs hn) hs hne
        (by simp only [Function.comp_apply, h1, h2, hax])
        (by simp only [Function.comp_apply, h1, h2, hax]) (hax _) (hax _)
    · rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq]
      norm_num
    · rintro k ⟨hk, hp, hkt⟩
      by_contra hkn
      have hn' : Perp n s :=
        ⟨fun e => hne (by rw [← h1, e, hax]), (comm_iff hn).mpr
        (eq_of_two (conj_mirror hs hn) hs hne
          (by simp only [Function.comp_apply, h1, h2, hax])
          (by simp only [Function.comp_apply, h1, h2, hax]) (hax _) (hax _))⟩
      obtain ⟨a, ha⟩ := perp_act hk hs hp hγ hr
      rw [ha] at hkt
      have hat := hγ.injective hkt
      have h3 : n (k (γ (t + 1))) = γ (t + 1) := by
        rw [ha, show 2 * a - (t + 1) = t - 1 by linarith, h1]
      have := ((common_point hk hn hkn _).mp h3).1
      rw [ha] at this
      have := hγ.injective this
      linarith
  · obtain ⟨n, ⟨hn, h1, h2⟩, huniq⟩ := one_mirror (Ne.symm hA)
    refine ⟨n, ⟨hn, ⟨fun e => hA (e ▸ h1), ?_⟩, h1⟩, ?_⟩
    · refine ((comm_iff hs).mpr (eq_of_two (conj_mirror hn hs) hn (Ne.symm hA)
        ?_ ?_ h1 h2)).symm
      · simp only [Function.comp_apply, h2, mirror_mirror hs]
      · simp only [Function.comp_apply, mirror_mirror hs, h1]
    · rintro k ⟨hk, hp, hkA⟩
      refine huniq k ⟨hk, hkA, ?_⟩
      have := congrFun hp.2 A
      simpa only [Function.comp_apply, hkA] using this

private theorem perp_unique {s m n : X → X} (hs : IsMirror s)
    (hm : IsMirror m) (hn : IsMirror n) (h1 : Perp m s) (h2 : Perp n s)
    {A : X} (mA : m A = A) (nA : n A = A) : m = n :=
  (one_perp hs A).unique ⟨hm, h1, mA⟩ ⟨hn, h2, nA⟩

/-- **A point or a perpendicular, not both** (§3.A): two different lines with
a common perpendicular have no common point. -/
theorem not_point_and_perp {m n s : X → X} (hm : IsMirror m) (hn : IsMirror n)
    (hs : IsMirror s) (hmn : m ≠ n) (h1 : Perp m s) (h2 : Perp n s) (O : X) :
    ¬ (m O = O ∧ n O = O) :=
  fun h => hmn (perp_unique hs hm hn h1 h2 h.1 h.2)

/-! ### Pencils: a point and a perpendicular -/

/-- **The elliptic pencil** (§3.A; Lučić, §16, Example 1): the lines through a
point `O` form a pencil. -/
theorem point_pencil (O : X) : IsPencil
    {m : X → X | IsMirror m ∧ m O = O} := by
  refine ⟨fun a ha => ha.1, ?_, ?_⟩
  · rintro a ⟨ha, aO⟩ b ⟨hb, bO⟩ c ⟨hc, cO⟩
    exact three_with_point ha hb hc (O := O) (by rw [aO, bO, cO])
  · intro p hp h
    refine ⟨hp, ?_⟩
    -- two different lines through `O`
    obtain ⟨a, ha, aO⟩ : ∃ a : X → X, IsMirror a ∧ a O = O := by
      obtain ⟨s, -, hs, -⟩ := facts (X := X).line
      obtain ⟨a, ha, -, aO⟩ := (one_perp hs O).exists
      exact ⟨a, ha, aO⟩
    obtain ⟨b, hb, hba, bO⟩ := (one_perp ha O).exists
    have hd := h a ⟨ha, aO⟩ b ⟨hb, bO⟩
    have hpd : ∀ z, p ((p ∘ b ∘ a) z) = b (a z) := fun z => mirror_mirror hp _
    have hne : p ∘ b ∘ a ≠ p := fun e => by
      obtain ⟨z, hz⟩ := comp_ne_id hb hba.1.symm
      refine hz (hp.1.injective ?_)
      exact congrFun e z
    refine ((common_point hd hp hne O).mp ?_).2
    rw [hpd, aO, bO]

/-- **The hyperbolic pencil** (§3.A; Lučić, §16, Example 2): the lines
perpendicular to a line `s` form a pencil. -/
theorem perp_pencil {s : X → X} (hs : IsMirror s) :
    IsPencil {m : X → X | IsMirror m ∧ Perp m s} := by
  obtain ⟨γ, hγ, hr⟩ := axis_line hs
  have tri : ∀ a b c : X → X, IsMirror a → IsMirror b → IsMirror c →
      Perp a s → Perp b s → Perp c s →
      IsMirror (c ∘ b ∘ a) ∧ Perp (c ∘ b ∘ a) s := by
    intro a b c ha hb hc pa pb pc
    obtain ⟨u, hu⟩ := perp_act ha hs pa hγ hr
    obtain ⟨v, hv⟩ := perp_act hb hs pb hγ hr
    obtain ⟨w, hw⟩ := perp_act hc hs pc hγ hr
    refine ⟨three_with_point ha hb hc (O := γ (w - v + u)) (by
      rw [hu, hv, hw]; ring_nf), ?_, ?_⟩
    · intro e
      have := congrFun e (γ (w - v + u + 1))
      simp only [Function.comp_apply, hu, hv, hw, on_axis hr] at this
      have := hγ.injective this
      linarith
    · funext z
      have e1 := fun z => congrFun pa.2 z
      have e2 := fun z => congrFun pb.2 z
      have e3 := fun z => congrFun pc.2 z
      simp only [Function.comp_apply] at e1 e2 e3 ⊢
      rw [e1, e2, e3]
  refine ⟨fun a ha => ha.1, fun a ha b hb c hc =>
    (tri a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2).1, ?_⟩
  intro p hp h
  refine ⟨hp, ?_⟩
  -- two different perpendiculars of `s`
  obtain ⟨a, ha, pa, a0⟩ := (one_perp hs (γ 0)).exists
  obtain ⟨b, hb, pb, b1⟩ := (one_perp hs (γ 1)).exists
  have hab : a ≠ b := by
    rintro rfl
    refine not_exists.mpr ?_ (perp_meet ha hs pa)
    rintro O ⟨-, hO⟩
    have := (hO _ ⟨a0, on_axis hr 0⟩).trans (hO _ ⟨b1, on_axis hr 1⟩).symm
    exact zero_ne_one (hγ.injective this)
  -- the perpendicular `e` of `s` through a point `P` of the line `p`
  obtain ⟨-, -, P, -, -, hP, -⟩ := id hp
  obtain ⟨e, he, pe, eP⟩ := (one_perp hs P).exists
  have hf := h a ⟨ha, pa⟩ b ⟨hb, pb⟩
  obtain ⟨hf', pf'⟩ := tri a b e ha hb he pa pb pe
  by_cases hff : p ∘ b ∘ a = e ∘ b ∘ a
  · have : p = e := by
      funext z
      have := congrFun hff (a (b z))
      simpa only [Function.comp_apply, mirror_mirror ha, mirror_mirror hb]
        using this
    exact this ▸ pe
  · exfalso
    have e1 : (p ∘ b ∘ a) ((e ∘ b ∘ a) P) = P := by
      have : (p ∘ b ∘ a) = fun z => p (e ((e ∘ b ∘ a) z)) := by
        funext z
        change p (b (a z)) = p (e (e (b (a z))))
        rw [mirror_mirror he]
      rw [this]
      change p (e ((e ∘ b ∘ a) ((e ∘ b ∘ a) P))) = P
      rw [mirror_mirror hf', eP, hP]
    have e2 := ((common_point hf' hf (Ne.symm hff) P).mp e1).1
    have e3 : e ∘ b ∘ a = e := perp_unique hs hf' he pf' pe e2 eP
    obtain ⟨z, hz⟩ := comp_ne_id hb hab
    exact hz (he.1.injective (congrFun e3 z))

/-! ### Normals -/

namespace Normals

open scoped Matrix

variable (N : Normals X)

include N

omit [AbsolutePlane X] in
/-- Two different mirrors have independent normals. -/
private theorem independent {a b : Fin 3 → ℝ} {m n : X → X} (ha : N.R a m)
    (hb : N.R b n) (hmn : m ≠ n) : LinearIndependent ℝ ![a, b] := by
  have h0 : a ≠ 0 := by
    rintro rfl
    simpa using N.unit ha
  rw [LinearIndependent.pair_iff' h0]
  rintro r rfl
  have h1 := N.unit hb
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, N.unit ha,
    mul_one] at h1
  refine hmn ((N.eq_iff ha hb).mpr ?_)
  rcases mul_self_eq_one_iff.mp h1 with rfl | rfl
  · exact .inl (one_smul _ _)
  · exact .inr (by simp)

omit N in
/-- Three vectors in the plane of two independent vectors are dependent. -/
private theorem in_plane {a b x y z : Fin 3 → ℝ}
    (h : LinearIndependent ℝ ![a, b]) (hx : Matrix.det ![a, b, x] = 0)
    (hy : Matrix.det ![a, b, y] = 0) (hz : Matrix.det ![a, b, z] = 0) :
    Matrix.det ![x, y, z] = 0 := by
  have key : ∀ v : Fin 3 → ℝ, Matrix.det ![a, b, v] = 0 →
      v ⬝ᵥ a ⨯₃ b = 0 := fun v hv => by
    rw [triple_product_permutation, triple_product_eq_det, hv]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨a ⨯₃ b, crossProduct_ne_zero_iff_linearIndependent.mpr h, ?_⟩
  ext i
  fin_cases i
  · exact key x hx
  · exact key y hy
  · exact key z hz

omit [AbsolutePlane X] in
omit N in
/-- A vector of the plane of `a` and `b` is a combination of them. -/
private theorem combination {a b x : Fin 3 → ℝ}
    (h : LinearIndependent ℝ ![a, b]) (hx : Matrix.det ![a, b, x] = 0) :
    ∃ r s : ℝ, x = r • a + s • b := by
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hx
  have e : v 0 • a + v 1 • b + v 2 • x = 0 := by
    rw [← hv]
    ext i
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h2 : v 2 ≠ 0 := fun h2 => by
    rw [h2, zero_smul, add_zero] at e
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.mp h _ _ e
    exact v0 (by ext i; fin_cases i <;> assumption)
  refine ⟨-(v 0 / v 2), -(v 1 / v 2), ?_⟩
  have : x = (v 2)⁻¹ • (v 2 • x) := by
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [this, show v 2 • x = -(v 0 • a + v 1 • b) from
    (neg_eq_of_add_eq_zero_right e).symm, smul_neg, smul_add, smul_smul,
    smul_smul, neg_smul, neg_smul, neg_add, div_eq_inv_mul, div_eq_inv_mul]

omit [AbsolutePlane X] [MetricSpace X] N in
private theorem det_combination (α β γ : Fin 3 → ℝ) (x y x' y' x'' y'' : ℝ) :
    Matrix.det ![x • β + y • γ, x' • γ + y' • α, x'' • α + y'' • β] =
      (x * x' * x'' + y * y' * y'') * Matrix.det ![α, β, γ] := by
  rw [← triple_product_eq_det, ← triple_product_eq_det, cross_apply,
    cross_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- Perpendicular mirrors have orthogonal normals. -/
private theorem perp_zero {a b : Fin 3 → ℝ} {m n : X → X} (ha : N.R a m)
    (hb : N.R b n) : Perp m n ↔ N.B a b = 0 := by
  have ua := N.unit ha
  have ub := N.unit hb
  have e : m ∘ n = n ∘ m ↔ m ∘ n ∘ m = n := comm_iff (N.mirror ha)
  rw [Perp, e, N.eq_iff (N.refl ha hb) hb, ne_eq, N.eq_iff ha hb]
  constructor
  · rintro ⟨h1, h | h⟩
    · have h2 : (2 * N.B a b) • a = 0 := by
        have := congrArg (fun v => b - v) h
        simpa using this.symm
      have h3 := congrArg (N.B a) h2
      simp only [map_smul, ua, smul_eq_mul, mul_one, map_zero] at h3
      linarith
    · have h2 : b = N.B a b • a := by
        have h3 : (2 : ℝ) • b = (2 : ℝ) • (N.B a b • a) := by
          rw [smul_smul, two_smul]
          nth_rewrite 1 [h]
          abel
        exact smul_right_injective _ two_ne_zero h3
      have h3 := ub
      rw [h2] at h3
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ua,
        mul_one] at h3
      exfalso
      apply h1
      rcases mul_self_eq_one_iff.mp h3 with h4 | h4 <;> rw [h4] at h2
      · exact .inl (by rw [h2, one_smul])
      · exact .inr (by rw [h2]; simp)
  · intro h
    refine ⟨?_, .inl (by rw [h]; simp)⟩
    rintro (rfl | rfl)
    · rw [ua] at h; exact one_ne_zero h
    · rw [map_neg, ua] at h; norm_num at h

omit [AbsolutePlane X] in
/-- The normal of a mirror that exchanges two lines is a multiple of the
difference or of the sum of their normals. -/
private theorem swap_sign {a b c : Fin 3 → ℝ} {m n k : X → X} (ha : N.R a m)
    (hb : N.R b n) (hc : N.R c k) (hmn : m ≠ n) (h : k ∘ m ∘ k = n) :
    ∃ t : ℝ, t ≠ 0 ∧ (t • c = a - b ∨ t • c = a + b) := by
  have h1 := (N.eq_iff (N.refl hc ha) hb).mp h
  refine ⟨2 * N.B c a, fun h0 => hmn ((N.eq_iff ha hb).mpr ?_), ?_⟩
  · simpa [h0] using h1
  · rcases h1 with h1 | h1 <;> rw [h1]
    · exact .inl (by abel)
    · exact .inr (by abel)

omit [AbsolutePlane X] in
/-- Mirrors with proportional normals are equal. -/
private theorem eq_of_smul {a b : Fin 3 → ℝ} {m n : X → X} (ha : N.R a m)
    (hb : N.R b n) {s t : ℝ} (hs : s ≠ 0) (h : s • a = t • b) : m = n := by
  by_contra hmn
  have h1 := LinearIndependent.pair_iff.mp (N.independent ha hb hmn) s (-t)
    (by rw [h]; simp)
  exact hs h1.1

end Normals

/-! ### Pencils in general -/

/-- **The theorem of transitivity** (§3.A; Lučić, Theorem 16.13). Let `a ≠ b`.
If the products of `a`, `b` with each of `x`, `y`, `z` are mirrors, then the
product of `x`, `y`, `z` is a mirror. -/
theorem transitivity {a b x y z : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hab : a ≠ b) (hx : IsMirror x) (hy : IsMirror y) (hz : IsMirror z)
    (h1 : IsMirror (x ∘ b ∘ a)) (h2 : IsMirror (y ∘ b ∘ a))
    (h3 : IsMirror (z ∘ b ∘ a)) : IsMirror (z ∘ y ∘ x) := by
  obtain ⟨N⟩ := facts (X := X).normals
  obtain ⟨α, hα⟩ := N.normal ha
  obtain ⟨β, hβ⟩ := N.normal hb
  obtain ⟨ξ, hξ⟩ := N.normal hx
  obtain ⟨η, hη⟩ := N.normal hy
  obtain ⟨ζ, hζ⟩ := N.normal hz
  rw [N.three hα hβ hξ] at h1
  rw [N.three hα hβ hη] at h2
  rw [N.three hα hβ hζ] at h3
  rw [N.three hξ hη hζ]
  exact Normals.in_plane (N.independent hα hβ hab) h1 h2 h3

/-- **The pencil of two lines** (§3.A): a pencil that contains two different
lines `a`, `b` is the set of all lines `x` for which `S_x S_b S_a` is a
mirror. -/
theorem pencil_eq {P : Set (X → X)} (hP : IsPencil P) {a b : X → X}
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    P = {x | IsMirror x ∧ IsMirror (x ∘ b ∘ a)} := by
  ext x
  refine ⟨fun hx => ⟨hP.1 x hx, hP.2.1 a ha b hb x hx⟩, fun hx => ?_⟩
  refine hP.2.2 x hx.1 fun c hc d hd => ?_
  exact transitivity (hP.1 a ha) (hP.1 b hb) hab (hP.1 c hc) (hP.1 d hd) hx.1
    (hP.2.1 a ha b hb c hc) (hP.2.1 a ha b hb d hd) hx.2

/-- **Two lines lie in exactly one pencil** (§3.A, the key theorem; Lučić,
Theorem 16.14). -/
theorem one_pencil {a b : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hab : a ≠ b) : ∃! P : Set (X → X), IsPencil P ∧ a ∈ P ∧ b ∈ P := by
  have h1 : IsMirror (a ∘ b ∘ a) := conj_mirror hb ha
  have h2 : IsMirror (b ∘ b ∘ a) := by
    have : b ∘ b ∘ a = a := funext fun z => mirror_mirror hb _
    rwa [this]
  refine ⟨{x | IsMirror x ∧ IsMirror (x ∘ b ∘ a)},
    ⟨⟨fun x hx => hx.1, ?_, ?_⟩, ⟨ha, h1⟩, hb, h2⟩, ?_⟩
  · intro x hx y hy z hz
    exact transitivity ha hb hab hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · intro p hp h
    exact ⟨hp, h a ⟨ha, h1⟩ b ⟨hb, h2⟩⟩
  · rintro Q ⟨hQ, aQ, bQ⟩
    exact pencil_eq hQ aQ bQ hab

/-- **In every order** (§3.A; Lučić, p. 124): if the product of three mirrors
is a mirror, so is their product in every other order. -/
theorem every_order {a b c : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (h : IsMirror (c ∘ b ∘ a)) :
    c ∘ b ∘ a = a ∘ b ∘ c ∧ IsMirror (a ∘ b ∘ c) ∧ IsMirror (b ∘ a ∘ c) ∧
      IsMirror (c ∘ a ∘ b) ∧ IsMirror (a ∘ c ∘ b) ∧ IsMirror (b ∘ c ∘ a) := by
  have rev : ∀ {x y z : X → X}, IsMirror x → IsMirror y → IsMirror z →
      IsMirror (z ∘ y ∘ x) → z ∘ y ∘ x = x ∘ y ∘ z := by
    intro x y z hx hy hz h
    funext w
    have := mirror_mirror h ((x ∘ y ∘ z) w)
    simpa only [Function.comp_apply, mirror_mirror hx, mirror_mirror hy,
      mirror_mirror hz] using this
  have turn : ∀ {x y z : X → X}, IsMirror z → IsMirror (z ∘ y ∘ x) →
      IsMirror (y ∘ x ∘ z) := by
    intro x y z hz h
    have := conj_mirror h hz
    have e : z ∘ (z ∘ y ∘ x) ∘ z = y ∘ x ∘ z :=
      funext fun w => mirror_mirror hz _
    rwa [e] at this
  have e1 := rev ha hb hc h
  have h1 : IsMirror (a ∘ b ∘ c) := e1 ▸ h
  have h2 := turn hc h
  have h3 := turn hb h2
  have h4 := turn ha h1
  have h5 := turn hb h4
  exact ⟨e1, h1, h2, h5, h3, h4⟩

/-- **The fourth line lies in the pencil too** (§3.A; Lučić, Theorem 16.15).
-/
theorem fourth_line {P : Set (X → X)} (hP : IsPencil P) {a b c : X → X}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) : c ∘ b ∘ a ∈ P := by
  have hA := hP.1 a ha
  have hB := hP.1 b hb
  have hC := hP.1 c hc
  have hd := hP.2.1 a ha b hb c hc
  by_cases hab : a = b
  · subst hab
    have : c ∘ a ∘ a = c := funext fun z => congrArg c (mirror_mirror hA z)
    rwa [this]
  · rw [pencil_eq hP ha hb hab]
    refine ⟨hd, ?_⟩
    have e := (every_order hA hB hC hd).1
    rw [e]
    -- `(a b c) b a` is the mirror `c`, moved by `b` and then by `a`
    exact conj_mirror (conj_mirror hC hB) hA

/-! ### The axis of two lines -/

/-- A mirror that exchanges two different lines exists. -/
private theorem swap_lines {a c : X → X} (ha : IsMirror a) (hc : IsMirror c) :
    ∃ m, IsMirror m ∧ m ∘ a ∘ m = c := by
  obtain ⟨N⟩ := facts (X := X).normals
  obtain ⟨α, hα⟩ := N.normal ha
  obtain ⟨γ, hγ⟩ := N.normal hc
  by_cases h : 0 < 1 - 1 * N.B α γ
  · exact N.swap hα hγ (.inl rfl) h
  · exact N.swap hα hγ (.inr rfl) (by linarith)

/-- **The axis of two lines of a pencil lies in the pencil** (§3.A; Lučić,
Theorem 16.16): if `S_m` carries `a` to a different line `c`, then `m` lies in
every pencil that contains `a` and `c`. -/
theorem axis_in_pencil {P : Set (X → X)} (hP : IsPencil P) {a c m : X → X}
    (ha : a ∈ P) (hc : c ∈ P) (hac : a ≠ c) (hm : IsMirror m)
    (h : m '' axis a = axis c) : m ∈ P := by
  have hA := hP.1 a ha
  have hC := hP.1 c hc
  rw [carries_iff hA hC hm] at h
  rw [pencil_eq hP ha hc hac]
  refine ⟨hm, ?_⟩
  have : m ∘ c ∘ a = a ∘ m ∘ a := by
    rw [← h]
    exact funext fun z => mirror_mirror hm _
  rw [this]
  exact conj_mirror hm hA

/-- **The product of three lines of a pencil** (§3.A; Lučić, Theorems 16.1 and
16.17). For four lines of one pencil, `S_c S_b S_a = S_d` exactly when the
reflection in a line `m` **of the same pencil** carries `a` to `c` and `b` to
`d`. -/
theorem three_reflections {P : Set (X → X)} (hP : IsPencil P)
    {a b c d : X → X} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) :
    c ∘ b ∘ a = d ↔ ∃ m ∈ P, m '' axis a = axis c ∧ m '' axis b = axis d := by
  have hA := hP.1 a ha
  have hB := hP.1 b hb
  have hC := hP.1 c hc
  have hD := hP.1 d hd
  -- `S_c S_b S_a = (m a m) b a = m a (a b m) = m b m`
  have key : ∀ m ∈ P, m ∘ a ∘ m = c → c ∘ b ∘ a = m ∘ b ∘ m := by
    intro m hm h
    have e := (every_order hA hB (hP.1 m hm) (hP.2.1 a ha b hb m hm)).1
    rw [← h]
    funext z
    have := congrFun e z
    simp only [Function.comp_apply] at this ⊢
    rw [this, mirror_mirror hA]
  constructor
  · intro h
    obtain ⟨m, hm, hac⟩ : ∃ m ∈ P, m ∘ a ∘ m = c := by
      by_cases hac : a = c
      · refine ⟨a, ha, ?_⟩
        rw [← hac]
        exact funext fun z => mirror_mirror hA _
      · obtain ⟨m, hm, h⟩ := swap_lines hA hC
        exact ⟨m, axis_in_pencil hP ha hc hac hm
          ((carries_iff hA hC hm).mpr h), h⟩
    have hM := hP.1 m hm
    exact ⟨m, hm, (carries_iff hA hC hM).mpr hac, (carries_iff hB hD hM).mpr
      ((key m hm hac).symm.trans h)⟩
  · rintro ⟨m, hm, h1, h2⟩
    have hM := hP.1 m hm
    rw [carries_iff hA hC hM] at h1
    rw [carries_iff hB hD hM] at h2
    rw [key m hm h1, h2]

/-- **A motion keeps only the pencil and the position of its two mirrors**
(§2, the Reference Point; Lučić, Theorems 16.1 and 16.17). For lines `a`, `b`,
`c`, `d` of one pencil, `S_b S_a = S_c S_d` exactly when the reflection in a
line **of the same pencil** carries `a` to `c` and `b` to `d`. -/
theorem same_motion_iff {P : Set (X → X)} (hP : IsPencil P)
    {a b c d : X → X} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) :
    b ∘ a = c ∘ d ↔ ∃ m ∈ P, m '' axis a = axis c ∧ m '' axis b = axis d := by
  rw [← three_reflections hP ha hb hc hd]
  have hC := mirror_mirror (hP.1 c hc)
  constructor
  · intro h
    rw [h]
    exact funext fun z => hC _
  · intro h
    rw [← h]
    exact funext fun z => (hC _).symm

/-- **When the line `m` may be any line** (§2 and §3.A). If one of the two
lines moves, `a ≠ c` or `b ≠ d`, then every mirror that carries `a` to `c` and
`b` to `d` lies in the pencil, and the condition "of the same pencil" may be
left out. -/
theorem same_motion_moved {P : Set (X → X)} (hP : IsPencil P)
    {a b c d : X → X} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (h : a ≠ c ∨ b ≠ d) : b ∘ a = c ∘ d ↔
      ∃ m, IsMirror m ∧ m '' axis a = axis c ∧ m '' axis b = axis d := by
  rw [same_motion_iff hP ha hb hc hd]
  constructor
  · rintro ⟨m, hm, h1⟩
    exact ⟨m, hP.1 m hm, h1⟩
  · rintro ⟨m, hm, h1, h2⟩
    refine ⟨m, ?_, h1, h2⟩
    rcases h with h | h
    · exact axis_in_pencil hP ha hc h hm h1
    · exact axis_in_pencil hP hb hd h hm h2

/-- **Why the line `m` must be taken from the pencil** (§2 and §3.A). Two
different perpendiculars `a`, `b` of a line `s` lie in one pencil, and `S_s`
carries `a` to `a` and `b` to `b`; yet `S_b S_a ≠ S_a S_b`. For example
`a : x = 0`, `b : x = 1` and `s : y = 0` in Euclid's plane. -/
theorem axis_needed {a b s : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hs : IsMirror s) (hab : a ≠ b) (h1 : Perp a s) (h2 : Perp b s) :
    s '' axis a = axis a ∧ s '' axis b = axis b ∧ b ∘ a ≠ a ∘ b := by
  refine ⟨((perp_iff hs ha).mp h1.symm).2, ((perp_iff hs hb).mp h2.symm).2,
    ?_⟩
  intro h
  obtain ⟨O, hO, -⟩ := perp_meet ha hb ⟨hab, h.symm⟩
  exact not_point_and_perp ha hb hs hab h1 h2 O hO

/-! ### Hjelmslev's theorem on reflections -/

/-- Two different mirrors that exchange the same two lines are perpendicular,
and there is no third one. -/
private theorem two_swaps {a b k l m : X → X} (ha : IsMirror a)
    (hb : IsMirror b) (hab : a ≠ b) (hk : IsMirror k) (hl : IsMirror l)
    (hm : IsMirror m) (h1 : k ∘ a ∘ k = b) (h2 : l ∘ a ∘ l = b)
    (h3 : m ∘ a ∘ m = b) (hkl : k ≠ l) : Perp k l ∧ (m = k ∨ m = l) := by
  obtain ⟨N⟩ := facts (X := X).normals
  obtain ⟨α, hα⟩ := N.normal ha
  obtain ⟨β, hβ⟩ := N.normal hb
  obtain ⟨κ, hκ⟩ := N.normal hk
  obtain ⟨μ, hμ⟩ := N.normal hm
  obtain ⟨l', hl'⟩ := N.normal hl
  have uα := N.unit hα
  have uβ := N.unit hβ
  have sy := N.symm α β
  obtain ⟨r, r0, hr⟩ := N.swap_sign hα hβ hκ hab h1
  obtain ⟨s, s0, hs⟩ := N.swap_sign hα hβ hl' hab h2
  obtain ⟨t, t0, ht⟩ := N.swap_sign hα hβ hμ hab h3
  have orth : N.B (r • κ) (s • l') = 0 → Perp k l := fun h => by
    rw [N.perp_zero hκ hl']
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left s0)).resolve_left
      r0
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · exact absurd (N.eq_of_smul hκ hl' r0 (hr.trans hs.symm)) hkl
  · refine ⟨orth ?_, ?_⟩
    · rw [hr, hs]
      simp only [map_add, map_sub, LinearMap.sub_apply]
      linarith
    · rcases ht with ht | ht
      · exact .inl (N.eq_of_smul hμ hκ t0 (ht.trans hr.symm))
      · exact .inr (N.eq_of_smul hμ hl' t0 (ht.trans hs.symm))
  · refine ⟨orth ?_, ?_⟩
    · rw [hr, hs]
      simp only [map_add, map_sub, LinearMap.add_apply]
      linarith
    · rcases ht with ht | ht
      · exact .inr (N.eq_of_smul hμ hl' t0 (ht.trans hs.symm))
      · exact .inl (N.eq_of_smul hμ hκ t0 (ht.trans hr.symm))
  · exact absurd (N.eq_of_smul hκ hl' r0 (hr.trans hs.symm)) hkl

/-- **Hjelmslev's theorem, two lines that meet** (§2; Lučić, Theorem 15.13).
Exactly two mirrors exchange two different lines with a common point `O`; they
pass through `O` and are perpendicular to each other. -/
theorem two_bisectors {a b : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hab : a ≠ b) {O : X} (aO : a O = O) (bO : b O = O) :
    ∃ m n, IsMirror m ∧ IsMirror n ∧ Perp m n ∧ m O = O ∧ n O = O ∧
      ∀ k, IsMirror k → (k '' axis a = axis b ↔ k = m ∨ k = n) := by
  obtain ⟨m, hm, h1⟩ := swap_lines ha hb
  have mO : m O = O := by
    by_contra hO
    refine hab (eq_of_two ha hb (Ne.symm hO) aO ?_ bO ?_)
    · have := congrFun h1 O
      simp only [Function.comp_apply, bO] at this
      rw [← mirror_mirror hm (a (m O)), this]
    · rw [← h1, Function.comp_apply, Function.comp_apply, mirror_mirror hm,
        aO]
  obtain ⟨n, hn, pn, nO⟩ := (one_perp hm O).exists
  -- the half-turn about `O` commutes with `a`
  have e := (every_order hm hn ha (three_with_point (O := O) hm hn ha
    (by rw [mO, nO, aO]))).1
  have h2 : n ∘ a ∘ n = b := by
    rw [← h1]
    funext z
    have e1 := congrFun e (m z)
    have e2 := congrFun pn.2
    simp only [Function.comp_apply, mirror_mirror hm] at e1 e2 ⊢
    rw [e1, e2, mirror_mirror hn]
  refine ⟨m, n, hm, hn, pn.symm, mO, nO, fun k hk => ?_⟩
  rw [carries_iff ha hb hk]
  constructor
  · intro h3
    exact (two_swaps ha hb hab hm hn hk h1 h2 h3 pn.1.symm).2
  · rintro (rfl | rfl)
    · exact h1
    · exact h2

/-- **Hjelmslev's theorem, two lines without a common point** (§2; Lučić,
Theorem 15.13): exactly one mirror exchanges them. -/
theorem one_midline {a b : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hab : ∀ O, ¬ (a O = O ∧ b O = O)) :
    ∃! m, IsMirror m ∧ m '' axis a = axis b := by
  have hne : a ≠ b := by
    rintro rfl
    obtain ⟨-, -, p, -, -, hp, -⟩ := ha
    exact hab p ⟨hp, hp⟩
  obtain ⟨m, hm, h1⟩ := swap_lines ha hb
  refine ⟨m, ⟨hm, (carries_iff ha hb hm).mpr h1⟩, ?_⟩
  rintro n ⟨hn, h2⟩
  rw [carries_iff ha hb hn] at h2
  by_contra hnm
  have hp := (two_swaps ha hb hne hn hm hm h2 h1 h1 hnm).1
  -- the common point of the two perpendicular mirrors lies on both lines
  obtain ⟨Q, ⟨nQ, mQ⟩, huniq⟩ := perp_meet hn hm hp
  have aQ : a Q = Q := by
    have h3 : n (m (a Q)) = a Q := by
      have := congrFun (h1.trans h2.symm) Q
      simp only [Function.comp_apply, mQ, nQ] at this
      rw [this, mirror_mirror hn]
    exact huniq _ ((common_point hm hn (Ne.symm hnm) _).mp h3).symm
  refine hab Q ⟨aQ, ?_⟩
  rw [← h1, Function.comp_apply, Function.comp_apply, mQ, aQ, mQ]

/-! ### Three mirrors: a mirror or a glide reflection -/

/-- **Three lines lie in one pencil exactly when the product of their mirrors
is a mirror** (§2 and §3.A). -/
theorem in_one_pencil {a b c : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) :
    IsMirror (c ∘ b ∘ a) ↔
      ∃ P : Set (X → X), IsPencil P ∧ a ∈ P ∧ b ∈ P ∧ c ∈ P := by
  refine ⟨fun h => ?_, fun ⟨P, hP, h1, h2, h3⟩ => hP.2.1 a h1 b h2 c h3⟩
  by_cases hab : a = b
  · -- a line different from `a`, or `c` itself
    subst hab
    obtain ⟨d, hd, had, hc⟩ : ∃ d, IsMirror d ∧ a ≠ d ∧ (c = a ∨ c = d) := by
      by_cases hac : a = c
      · obtain ⟨-, -, p, -, -, -, -⟩ := id ha
        obtain ⟨d, hd, pd, -⟩ := (one_perp ha p).exists
        exact ⟨d, hd, pd.1.symm, .inl hac.symm⟩
      · exact ⟨c, hc, hac, .inr rfl⟩
    obtain ⟨P, ⟨hP, h1, h2⟩, -⟩ := one_pencil ha hd had
    rcases hc with rfl | rfl
    · exact ⟨P, hP, h1, h1, h1⟩
    · exact ⟨P, hP, h1, h1, h2⟩
  · obtain ⟨P, ⟨hP, h1, h2⟩, -⟩ := one_pencil ha hb hab
    refine ⟨P, hP, h1, h2, ?_⟩
    rw [pencil_eq hP h1 h2 hab]
    exact ⟨hc, h⟩

/-- **The half-turn** (§2: `S_O` for `a ⊥ b`). The product of two
perpendicular mirrors through `O` does not depend on the pair. -/
theorem half_turn {a b c d : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (hd : IsMirror d) (hab : Perp a b) (hcd : Perp c d)
    {O : X} (aO : a O = O) (bO : b O = O) (cO : c O = O) (dO : d O = O) :
    b ∘ a = d ∘ c := by
  have hm := three_with_point (O := O) ha hb hd (by rw [aO, bO, dO])
  -- the line `d b a` is perpendicular to `d` at `O`, so it is `c`
  have e : d ∘ b ∘ a = c := by
    refine perp_unique hd hm hc ⟨fun h => ?_, ?_⟩ hcd (A := O)
      (by simp only [Function.comp_apply, aO, bO, dO]) cO
    · obtain ⟨z, hz⟩ := comp_ne_id hb hab.1
      exact hz (hd.1.injective (congrFun h z))
    · have e1 := (every_order ha hb hd hm).1
      funext z
      have e2 := congrFun e1 (d z)
      have e3 := congrFun hab.2 z
      simp only [Function.comp_apply, mirror_mirror hd] at e2 e3 ⊢
      rw [e2, e3]
  rw [← e]
  exact funext fun z => (mirror_mirror hd _).symm

/-- **The half-turn is the mirror in a point** (§2: `S_O` for `a ⊥ b`). The
product of two perpendicular mirrors through `O` carries each point `Z` to the
point `Z'` for which `O` is the midpoint of `Z Z'`. -/
theorem point_mirror {a b : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hab : Perp a b) {O : X} (aO : a O = O) (bO : b O = O) (Z : X) :
    dist Z O = dist O (b (a Z)) ∧ dist Z (b (a Z)) = 2 * dist Z O := by
  by_cases hZ : Z = O
  · rw [hZ, aO, bO]
    simp
  -- the pair may be the line `Z O` and its perpendicular at `O`
  obtain ⟨s, hs, sZ, sO⟩ := some_line Z O
  obtain ⟨m, hm, pm, mZ⟩ := (one_perp hs Z).exists
  obtain ⟨n, hn, pn, nO⟩ := (one_perp hs O).exists
  have e := congrFun (half_turn ha hb hs hn hab pn.symm aO bO sO nO) Z
  simp only [Function.comp_apply, sZ] at e
  rw [e]
  exact (translation_points hm hn hs pm pn ⟨mZ, sZ⟩ ⟨nO, sO⟩).2.1

/-- **A turn moves equal circles equally** (§2). The product of two mirrors
through `O` keeps `O`, and points at one distance from `O` move by one
distance. -/
theorem rotation_points {m n : X → X} (hm : IsMirror m) (hn : IsMirror n)
    {O : X} (mO : m O = O) (nO : n O = O) :
    n (m O) = O ∧ ∀ Z W, dist Z O = dist W O →
      dist Z (n (m Z)) = dist W (n (m W)) := by
  refine ⟨by rw [mO, nO], fun Z W h => ?_⟩
  by_cases hZW : Z = W
  · rw [hZW]
  obtain ⟨k, hk, hkZ, hO⟩ := facts.swap Z W hZW
  have kO := hO O (by rw [dist_comm, h, dist_comm])
  -- `n m k = k m n`
  have e := (every_order hk hm hn (three_with_point (O := O) hk hm hn
    (by rw [kO, mO, nO]))).1
  have e1 : n (m W) = k (m (n Z)) := by
    rw [← hkZ]; exact congrFun e Z
  have e2 : dist Z (m (n Z)) = dist (n (m Z)) Z := by
    rw [← hm.1.dist_eq Z, mirror_mirror hm, ← hn.1.dist_eq (m Z),
      mirror_mirror hn]
  rw [e1, ← hkZ, hk.1.dist_eq, e2, dist_comm]

/-- Two points are exchanged by a half-turn. -/
private theorem exchange (A B : X) : ∃ (l m : X → X) (O : X), IsMirror l ∧
    IsMirror m ∧ Perp l m ∧ l O = O ∧ m O = O ∧ m (l A) = B ∧ l A = A ∧
      dist A O = dist A B / 2 ∧ dist O B = dist A B / 2 := by
  obtain ⟨l, γ, hl, hγ, hr, h0, h1⟩ := line_through A B
  set t := dist A B / 2 with ht
  have hax := on_axis hr
  obtain ⟨m, hm, pm, hmt⟩ := (one_perp hl (γ t)).exists
  obtain ⟨u, hu⟩ := perp_act hm hl pm hγ hr
  have hut : u = t := by
    rw [hu] at hmt
    have := hγ.injective hmt
    linarith
  have t0 : 0 ≤ t := by positivity
  refine ⟨l, m, γ t, hl, hm, pm.symm, hax t, hmt, ?_, ?_, ?_, ?_⟩
  · rw [← h0, hax, hu, hut, ← h1]
    congr 1
    rw [ht]; ring
  · rw [← h0, hax]
  · rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg t0]
  · rw [← h1, hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg
      (by linarith)]
    linarith

/-- An isometry that is a product of three mirrors and moves `X`, written with
a half-turn about the middle of `X` and its image. -/
private theorem glide_at {a b c : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (h : ¬ IsMirror (c ∘ b ∘ a)) (A : X) :
    ∃ (s p q : X → X) (O : X), IsMirror s ∧ IsMirror p ∧ IsMirror q ∧
      Perp p s ∧ Perp q s ∧ p ≠ q ∧ c ∘ b ∘ a = s ∘ q ∘ p ∧
      s O = O ∧ q O = O ∧ p A = A ∧ dist A O = dist A (c (b (a A))) / 2 ∧
      dist O (c (b (a A))) = dist A (c (b (a A))) / 2 := by
  obtain ⟨l, m, O, hl, hm, hlm, lO, mO, hAB, hlA, d1, d2⟩ :=
    exchange A (c (b (a A)))
  -- the half-turn `m l` followed by the isometry keeps `A`
  obtain ⟨u, v, hu, hv, e⟩ := facts.four a b c m ha hb hc hm
  have hp : IsMirror (l ∘ v ∘ u) := by
    refine three_with_point hu hv hl (O := A) ?_
    have := congrFun e A
    simp only [Function.comp_apply] at this
    rw [← this, ← hAB, mirror_mirror hm, mirror_mirror hl]
  set p := l ∘ v ∘ u with hpdef
  have hpA : p A = A := by
    have := congrFun e A
    simp only [Function.comp_apply] at this
    change l (v (u A)) = A
    rw [← this, ← hAB, mirror_mirror hm, mirror_mirror hl]
  have hJ : ∀ z, c (b (a z)) = m (l (p z)) := fun z => by
    have := congrFun e z
    simp only [Function.comp_apply] at this
    change _ = m (l (l (v (u z))))
    rw [mirror_mirror hl, ← this, mirror_mirror hm]
  obtain ⟨s, hs, ps, sO⟩ := (one_perp hp O).exists
  obtain ⟨q, hq, pq, qO⟩ := (one_perp hs O).exists
  have hH := half_turn hl hm hq hs hlm pq lO mO qO sO
  have hJ' : c ∘ b ∘ a = s ∘ q ∘ p := funext fun z =>
    (hJ z).trans (congrFun hH (p z))
  refine ⟨s, p, q, O, hs, hp, hq, ps.symm, pq, ?_, hJ', sO, qO, hpA, d1, d2⟩
  rintro hpq
  apply h
  have : c ∘ b ∘ a = s := by
    rw [hJ', ← hpq]
    exact funext fun z => congrArg s (mirror_mirror hp z)
  rwa [this]

/-- **A mirror or a glide reflection** (§2; Lučić, Theorem 20.2). If the
product of three mirrors is not a mirror, that is, if the three lines lie in
no common pencil, it is a glide reflection: a translation along a line `s`,
the product of two different mirrors `p`, `q` perpendicular to `s`, and the
mirror `s`, in either order. -/
theorem mirror_or_glide {a b c : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) : IsMirror (c ∘ b ∘ a) ∨
      ∃ s p q, IsMirror s ∧ IsMirror p ∧ IsMirror q ∧ Perp p s ∧ Perp q s ∧
        p ≠ q ∧ c ∘ b ∘ a = s ∘ q ∘ p ∧ c ∘ b ∘ a = q ∘ p ∘ s := by
  by_cases h : IsMirror (c ∘ b ∘ a)
  · exact .inl h
  · obtain ⟨-, -, A, -⟩ := id ha
    obtain ⟨s, p, q, -, hs, hp, hq, ps, qs, hpq, e, -⟩ :=
      glide_at ha hb hc h A
    refine .inr ⟨s, p, q, hs, hp, hq, ps, qs, hpq, e, e.trans ?_⟩
    funext z
    have e1 := congrFun ps.2 z
    have e2 := congrFun qs.2 (p z)
    simp only [Function.comp_apply] at e1 e2 ⊢
    rw [← e2, ← e1]

/-- **A glide reflection keeps no point** (§2). So it is never a mirror, and
the two cases of `mirror_or_glide` exclude each other. -/
theorem glide_no_point {s p q : X → X} (hs : IsMirror s) (hp : IsMirror p)
    (hq : IsMirror q) (ps : Perp p s) (qs : Perp q s) (hpq : p ≠ q) :
    (∀ Z, s (q (p Z)) ≠ Z) ∧ ¬ IsMirror (s ∘ q ∘ p) := by
  have h : ¬ IsMirror (s ∘ q ∘ p) := fun h => by
    have : s ∈ {m : X → X | IsMirror m ∧ Perp m s} := by
      rw [pencil_eq (perp_pencil hs) (a := p) (b := q) ⟨hp, ps⟩ ⟨hq, qs⟩ hpq]
      exact ⟨hs, h⟩
    exact this.2.1 rfl
  exact ⟨fun Z hZ => h (three_with_point hp hq hs hZ), h⟩

/-- A segment has one midpoint, the centre of the half-turn that exchanges its
ends. -/
private theorem centre {a b : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hab : Perp a b) {O A M : X} (aO : a O = O) (bO : b O = O)
    (h1 : dist A M = dist A (b (a A)) / 2)
    (h2 : dist M (b (a A)) = dist A (b (a A)) / 2) : M = O := by
  obtain ⟨l, γ, hl, hγ, hr, h0, hd⟩ := line_through A O
  have hax := on_axis hr
  obtain ⟨m, hm, pm, mO⟩ := (one_perp hl O).exists
  have lO : l O = O := by rw [← hd]; exact hax _
  have lA : l A = A := by rw [← h0]; exact hax _
  have e : b (a A) = m A := by
    have := congrFun (half_turn ha hb hl hm hab pm.symm aO bO lO mO) A
    simpa only [Function.comp_apply, lA] using this
  rw [e] at h1 h2
  obtain ⟨u, hu⟩ := perp_act hm hl pm hγ hr
  have hu' : u = dist A O := by
    have h3 := mO
    rw [← hd, hu] at h3
    have := hγ.injective h3
    linarith
  have hB : l (m A) = m A := by rw [← h0, hu, hax]
  have hM := facts.between A (m A) M (by rw [h1, h2]; ring) l hl lA hB
  obtain ⟨w, rfl⟩ := on_line hr hM
  rw [← hd, ← hu']
  congr 1
  rw [← h0, hu, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq] at h1 h2
  have u0 : 0 ≤ u := hu' ▸ dist_nonneg
  have e1 : |0 - (2 * u - 0)| = 2 * u := by
    rw [show (0 : ℝ) - (2 * u - 0) = -(2 * u) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  rw [e1] at h1 h2
  linarith [neg_abs_le (0 - w), neg_abs_le (w - (2 * u - 0))]

/-- **The theorem of Chasles and Hjelmslev** (§2; Lučić, Theorem 20.3). Let
`J` be an indirect isometry, a product of three mirrors. The midpoints `M` of
all segments from `X` to `J X` lie on one line. -/
theorem chasles_hjelmslev {a b c J : X → X} (ha : IsMirror a)
    (hb : IsMirror b) (hc : IsMirror c) (hJ : J = c ∘ b ∘ a) :
    ∃ s, IsMirror s ∧ ∀ Z M, dist Z M = dist Z (J Z) / 2 →
      dist M (J Z) = dist Z (J Z) / 2 → s M = M := by
  subst hJ
  rcases mirror_or_glide ha hb hc with h
    | ⟨s, p, q, hs, hp, hq, ps, qs, -, e, -⟩
  · refine ⟨_, h, fun Z M h1 h2 => ?_⟩
    by_cases hZ : (c ∘ b ∘ a) Z = Z
    · rw [hZ, dist_self, zero_div, dist_eq_zero] at h1
      rw [← h1, hZ]
    · have := (bisector (Ne.symm hZ)).2 _ h rfl
      have hM : M ∈ axis (c ∘ b ∘ a) := by
        rw [this]
        change dist M Z = _
        rw [dist_comm, h1, h2]
      exact hM
  · refine ⟨s, hs, fun Z M h1 h2 => ?_⟩
    -- the perpendicular `n` of `s` through `Z`, and the line `k = q p n`
    obtain ⟨n, hn, pn, nZ⟩ := (one_perp hs Z).exists
    have hP := perp_pencil hs
    have hk := fourth_line hP (a := n) (b := p) (c := q) ⟨hn, pn⟩ ⟨hp, ps⟩
      ⟨hq, qs⟩
    obtain ⟨O, ⟨kO, sO⟩, -⟩ := perp_meet hk.1 hs hk.2
    have eZ : (c ∘ b ∘ a) Z = s ((q ∘ p ∘ n) Z) := by
      rw [e]
      simp only [Function.comp_apply, nZ]
    rw [eZ] at h1 h2
    rw [centre hk.1 hs hk.2 kO sO h1 h2, sO]

/-! ### Triangles -/

/-- **The perpendicular bisectors of a triangle lie in one pencil** (§3.B;
Lučić, Theorem 16.2). -/
theorem bisectors_pencil {A B C : X} {p q r : X → X} (hp : IsMirror p)
    (hq : IsMirror q) (hr : IsMirror r) (h1 : p B = C) (h2 : q C = A)
    (h3 : r A = B) : ∃ P : Set (X → X), IsPencil P ∧ p ∈ P ∧ q ∈ P ∧ r ∈ P :=
  (in_one_pencil hp hq hr).mp
    (three_with_point hp hq hr (O := B) (by rw [h1, h2, h3]))

/-- **The theorem of normals** (§3.B; Lučić, Theorem 16.7). Let the lines `a`,
`b`, `c` lie in one pencil, let `a'` be perpendicular to `a` at `A` and `c'`
to `c` at `C`, and let `l` be the line `A C`. Then `a'`, `b`, `c'` lie in one
pencil exactly when the line `d` with `S_c S_b S_a = S_d` is perpendicular to
`l`. -/
theorem theorem_of_normals {P : Set (X → X)} (hP : IsPencil P)
    {a b c a' c' l : X → X} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (ha' : IsMirror a') (hc' : IsMirror c') (hl : IsMirror l)
    (pa : Perp a' a) (pc : Perp c' c) {A C : X} (hAC : A ≠ C)
    (hA : a A = A ∧ a' A = A ∧ l A = A) (hC : c C = C ∧ c' C = C ∧ l C = C) :
    (∃ Q : Set (X → X), IsPencil Q ∧ a' ∈ Q ∧ b ∈ Q ∧ c' ∈ Q) ↔
      Perp (c ∘ b ∘ a) l := by
  have iA := hP.1 a ha
  have iB := hP.1 b hb
  have iC := hP.1 c hc
  have hd := hP.2.1 a ha b hb c hc
  obtain ⟨m, hm, pm, mA⟩ := (one_perp hl A).exists
  obtain ⟨n, hn, pn, nC⟩ := (one_perp hl C).exists
  have hmn : m ≠ n := fun h => by
    subst h
    obtain ⟨Q, -, hQ⟩ := perp_meet hm hl pm
    exact hAC ((hQ A ⟨mA, hA.2.2⟩).trans (hQ C ⟨nC, hC.2.2⟩).symm)
  -- the half-turns at `A` and at `C`
  have e1 : ∀ z, a (a' z) = l (m z) := congrFun
    (half_turn ha' iA hm hl pa pm hA.2.1 hA.1 mA hA.2.2)
  have e2 : ∀ z, c' (c z) = n (l z) := congrFun
    (half_turn iC hc' hl hn pc.symm pn.symm hC.1 hC.2.1 hC.2.2 nC)
  have e : c' ∘ b ∘ a' = n ∘ (l ∘ (c ∘ b ∘ a) ∘ l) ∘ m := by
    funext z
    simp only [Function.comp_apply]
    rw [← e1, ← e2, mirror_mirror iA, mirror_mirror iC]
  have hd' := conj_mirror hd hl
  -- `d` is perpendicular to `l` when its image `l d l` is
  have pd : Perp (l ∘ (c ∘ b ∘ a) ∘ l) l ↔ Perp (c ∘ b ∘ a) l := by
    constructor
    · intro h
      have : l ∘ (c ∘ b ∘ a) ∘ l = c ∘ b ∘ a := by
        have h3 := (comm_iff hl).mp h.2.symm
        rw [← h3]
        funext z
        simp only [Function.comp_apply, mirror_mirror hl]
      rwa [this] at h
    · intro h
      rwa [(comm_iff hl).mp h.2.symm]
  rw [← in_one_pencil ha' iB hc', e, ← pd]
  have hP' := perp_pencil hl
  constructor
  · intro h
    have h5 : l ∘ (c ∘ b ∘ a) ∘ l ∈ {k : X → X | IsMirror k ∧ Perp k l} := by
      rw [pencil_eq hP' (a := m) (b := n) ⟨hm, pm⟩ ⟨hn, pn⟩ hmn]
      exact ⟨hd', (every_order hm hd' hn h).2.2.2.2.2⟩
    exact h5.2
  · intro h
    exact hP'.2.1 m ⟨hm, pm⟩ _ ⟨hd', h⟩ n ⟨hn, pn⟩

/-- **The altitudes of a triangle lie in one pencil** (§3.B; Lučić, Theorem
16.8), in every absolute plane. Here `a`, `b`, `c` are the lines `B C`, `C A`,
`A B` of the triangle `A B C`; the altitudes `p`, `q`, `r` pass through `A`,
`B`, `C` and are perpendicular to `a`, `b`, `c`. The reason: up to factors,
the normals of the altitudes are `⟨c,a⟩ b - ⟨a,b⟩ c`, `⟨a,b⟩ c - ⟨b,c⟩ a` and
`⟨b,c⟩ a - ⟨c,a⟩ b`, and their sum is zero. -/
theorem altitudes_pencil {A B C : X} (tri : Triangle A B C)
    {a b c p q r : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (hp : IsMirror p) (hq : IsMirror q) (hr : IsMirror r)
    (hA : b A = A ∧ c A = A) (hB : c B = B ∧ a B = B) (hC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (rC : r C = C ∧ Perp r c) :
    ∃ P : Set (X → X), IsPencil P ∧ p ∈ P ∧ q ∈ P ∧ r ∈ P := by
  have hbc : b ≠ c := fun h => tri ⟨b, hb, hA.1, h ▸ hB.1, hC.2⟩
  have hca : c ≠ a := fun h => tri ⟨c, hc, hA.2, hB.1, h ▸ hC.1⟩
  have hab : a ≠ b := fun h => tri ⟨a, ha, h ▸ hA.1, hB.2, hC.1⟩
  rw [← in_one_pencil hp hq hr]
  -- a line through the common point of two lines lies in their pencil
  have mem : ∀ {x y z : X → X} {O : X}, IsMirror x → IsMirror y → IsMirror z →
      x O = O → y O = O → z O = O → IsMirror (z ∘ y ∘ x) := by
    intro x y z O hx hy hz h1 h2 h3
    exact three_with_point hx hy hz (O := O) (by rw [h1, h2, h3])
  have m1 := mem hb hc hp hA.1 hA.2 pA.1
  have m2 := mem hc ha hq hB.1 hB.2 qB.1
  have m3 := mem ha hb hr hC.1 hC.2 rC.1
  obtain ⟨N⟩ := facts (X := X).normals
  obtain ⟨α, hα⟩ := N.normal ha
  obtain ⟨β, hβ⟩ := N.normal hb
  obtain ⟨γ, hγ⟩ := N.normal hc
  obtain ⟨π, hπ⟩ := N.normal hp
  obtain ⟨κ, hκ⟩ := N.normal hq
  obtain ⟨ρ, hρ⟩ := N.normal hr
  rw [N.three hβ hγ hπ] at m1
  rw [N.three hγ hα hκ] at m2
  rw [N.three hα hβ hρ] at m3
  obtain ⟨x, y, e1⟩ := Normals.combination (N.independent hβ hγ hbc) m1
  obtain ⟨x', y', e2⟩ := Normals.combination (N.independent hγ hα hca) m2
  obtain ⟨x'', y'', e3⟩ := Normals.combination (N.independent hα hβ hab) m3
  have o1 := (N.perp_zero hπ hα).mp pA.2
  have o2 := (N.perp_zero hκ hβ).mp qB.2
  have o3 := (N.perp_zero hρ hγ).mp rC.2
  have s1 := N.symm β α
  have s2 := N.symm γ β
  have s3 := N.symm γ α
  -- no two sides are perpendicular to the third
  have d1 : ¬ (N.B α β = 0 ∧ N.B α γ = 0) := fun h => hbc
    (perp_unique ha hb hc ((N.perp_zero hα hβ).mpr h.1).symm
      ((N.perp_zero hα hγ).mpr h.2).symm hA.1 hA.2)
  have d2 : ¬ (N.B α β = 0 ∧ N.B β γ = 0) := fun h => hca
    (perp_unique hb hc ha ((N.perp_zero hβ hγ).mpr h.2).symm
      ((N.perp_zero hα hβ).mpr h.1) hB.1 hB.2)
  have d3 : ¬ (N.B α γ = 0 ∧ N.B β γ = 0) := fun h => hab
    (perp_unique hc ha hb ((N.perp_zero hα hγ).mpr h.1)
      ((N.perp_zero hβ hγ).mpr h.2) hC.1 hC.2)
  rw [e1] at o1
  rw [e2] at o2
  rw [e3] at o3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at o1 o2 o3
  rw [s1, s3] at o1
  rw [s2] at o2
  set u := N.B β γ
  set v := N.B α γ
  set w := N.B α β
  have key : x * x' * x'' + y * y' * y'' = 0 := by
    by_cases hw : w = 0
    · have hu : u ≠ 0 := fun h => d2 ⟨hw, h⟩
      have hv : v ≠ 0 := fun h => d1 ⟨hw, h⟩
      have h1 : y = 0 := by
        rw [hw, mul_zero, zero_add] at o1
        exact (mul_eq_zero.mp o1).resolve_right hv
      have h2 : x' = 0 := by
        rw [hw, mul_zero, add_zero] at o2
        exact (mul_eq_zero.mp o2).resolve_right hu
      rw [h1, h2]; ring
    · by_cases hv : v = 0
      · have hu : u ≠ 0 := fun h => d3 ⟨hv, h⟩
        have h1 : x = 0 := by
          rw [hv, mul_zero, add_zero] at o1
          exact (mul_eq_zero.mp o1).resolve_right hw
        have h2 : y'' = 0 := by
          rw [hv, mul_zero, zero_add] at o3
          exact (mul_eq_zero.mp o3).resolve_right hu
        rw [h1, h2]; ring
      · have h1 : x = -(y * v) / w := by
          field_simp; linarith
        have h3 : x'' = -(y'' * u) / v := by
          field_simp; linarith
        rw [h1, h3]
        field_simp
        linear_combination y * y'' * o2
  rw [N.three hπ hκ hρ, e1, e2, e3, Normals.det_combination, key, zero_mul]

/-! ### Epicycles -/

/-- A pencil contains two different lines. -/
private theorem two_lines {P : Set (X → X)} (hP : IsPencil P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b := by
  obtain ⟨s, -, hs, -⟩ := facts (X := X).line
  by_contra! h
  by_cases hne : ∃ a, a ∈ P
  · obtain ⟨a, ha⟩ := hne
    have hA := hP.1 a ha
    obtain ⟨-, -, A, -⟩ := id hA
    obtain ⟨p, hp, pa, -⟩ := (one_perp hA A).exists
    refine pa.1 (h a ha p (hP.2.2 p hp fun c hc d hd => ?_)).symm
    rw [← h a ha c hc, ← h a ha d hd]
    have : p ∘ a ∘ a = p := funext fun z => congrArg p (mirror_mirror hA z)
    rwa [this]
  · push Not at hne
    exact hne s (hP.2.2 s hs fun c hc => absurd hc (hne c))

/-- **A pencil has a line through every point** (§3; Lučić, Theorem 16.11),
and only one, unless the point is the centre of the pencil. -/
theorem line_of_pencil {P : Set (X → X)} (hP : IsPencil P) (A : X) :
    (∃ m ∈ P, m A = A) ∧
      (P ≠ {m | IsMirror m ∧ m A = A} → ∃! m, m ∈ P ∧ m A = A) := by
  have ex : ∃ m ∈ P, m A = A := by
    obtain ⟨a, ha, b, hb, hab⟩ := two_lines hP
    have hA := hP.1 a ha
    have hB := hP.1 b hb
    by_cases h1 : a A = A
    · exact ⟨a, ha, h1⟩
    by_cases h2 : a A = b A
    · exact absurd ((bisector (Ne.symm h1)).1.unique ⟨hA, rfl⟩ ⟨hB, h2.symm⟩)
        hab
    -- the mirror `r` between `a A` and `b A` lies in the pencil,
    -- and so does `b r a`
    obtain ⟨r, ⟨hr, hrA⟩, -⟩ := (bisector h2).1
    have h3 := three_with_point hA hr hB (O := A)
      (by rw [hrA, mirror_mirror hB])
    have rP : r ∈ P := by
      rw [pencil_eq hP ha hb hab]
      exact ⟨hr, (every_order hA hr hB h3).2.2.2.2.2⟩
    exact ⟨_, fourth_line hP ha rP hb, by
      simp only [Function.comp_apply, hrA, mirror_mirror hB]⟩
  refine ⟨ex, fun h => ?_⟩
  obtain ⟨m, hm, hmA⟩ := ex
  refine ⟨m, ⟨hm, hmA⟩, fun n hn => ?_⟩
  by_contra hnm
  have hQ := point_pencil (X := X) A
  apply h
  rw [pencil_eq hP hn.1 hm hnm, ← pencil_eq hQ (a := n) (b := m)
    ⟨hP.1 n hn.1, hn.2⟩ ⟨hP.1 m hm, hmA⟩ hnm]

/-- **An epicycle** (§3.B; Lučić, §17): the images of one point in the mirrors
of a pencil. -/
def epicycle {Y : Type*} (P : Set (Y → Y)) (A : Y) : Set Y :=
  {Z | ∃ p ∈ P, p A = Z}

/-- **Any point of an epicycle draws it** (§3.B; Lučić, Theorem 17.2). -/
theorem epicycle_eq {P : Set (X → X)} (hP : IsPencil P) {A B : X}
    (hB : B ∈ epicycle P A) : epicycle P B = epicycle P A := by
  have sub : ∀ {A B : X}, B ∈ epicycle P A → epicycle P B ⊆ epicycle P A := by
    rintro A B ⟨p, hp, rfl⟩ Z ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hrA⟩ := (line_of_pencil hP A).1
    exact ⟨_, fourth_line hP hr hp hq, by
      simp only [Function.comp_apply, hrA]⟩
  refine Set.Subset.antisymm (sub hB) (sub ?_)
  obtain ⟨p, hp, rfl⟩ := hB
  exact ⟨p, hp, mirror_mirror (hP.1 p hp) A⟩

/-- **One epicycle through three points** (§3.B; Lučić, p. 137): for three
different points of an absolute plane there is exactly one pencil whose
epicycle through `A` passes through `B` and `C`. So every triangle has exactly
one circumscribed epicycle. -/
theorem one_epicycle {A B C : X} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃! P : Set (X → X), IsPencil P ∧ B ∈ epicycle P A ∧ C ∈ epicycle P A := by
  obtain ⟨r, ⟨hr, hrA⟩, r1⟩ := (bisector hAB).1
  obtain ⟨q, ⟨hq, hqA⟩, q1⟩ := (bisector hAC).1
  have hrq : r ≠ q := fun h => hBC (by rw [← hrA, ← hqA, h])
  obtain ⟨P, ⟨hP, rP, qP⟩, P1⟩ := one_pencil hr hq hrq
  refine ⟨P, ⟨hP, ⟨r, rP, hrA⟩, ⟨q, qP, hqA⟩⟩, ?_⟩
  rintro Q ⟨hQ, ⟨r', hr', e1⟩, ⟨q', hq', e2⟩⟩
  refine P1 Q ⟨hQ, ?_, ?_⟩
  · exact r1 r' ⟨hQ.1 _ hr', e1⟩ ▸ hr'
  · exact q1 q' ⟨hQ.1 _ hq', e2⟩ ▸ hq'

/-- **Two epicycles share at most two points** (§3.B; Lučić, Theorem 17.4):
two epicycles with three common points are equal. -/
theorem two_epicycles {P Q : Set (X → X)} (hP : IsPencil P) (hQ : IsPencil Q)
    {X₁ X₂ A B C : X} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h₁ : A ∈ epicycle P X₁ ∧ B ∈ epicycle P X₁ ∧ C ∈ epicycle P X₁)
    (h₂ : A ∈ epicycle Q X₂ ∧ B ∈ epicycle Q X₂ ∧ C ∈ epicycle Q X₂) :
    epicycle P X₁ = epicycle Q X₂ := by
  have e₁ := epicycle_eq hP h₁.1
  have e₂ := epicycle_eq hQ h₂.1
  rw [← e₁] at h₁ ⊢
  rw [← e₂] at h₂ ⊢
  rw [(one_epicycle hAB hAC hBC).unique ⟨hP, h₁.2⟩ ⟨hQ, h₂.2⟩]

/-- **A motion slides each point along its epicycle** (§2 and §3.B). Every
mirror of a pencil carries each epicycle of the pencil to itself, and so does
the product of two of them: a rotation the circles about `O`, a translation
the equidistant curves, the third motion the horocycles. -/
theorem motion_epicycle {P : Set (X → X)} (hP : IsPencil P) {a b : X → X}
    (ha : a ∈ P) (hb : b ∈ P) {A Z : X} (hZ : Z ∈ epicycle P A) :
    a Z ∈ epicycle P A ∧ b (a Z) ∈ epicycle P A := by
  have h1 : a Z ∈ epicycle P A := epicycle_eq hP hZ ▸ ⟨a, ha, rfl⟩
  exact ⟨h1, epicycle_eq hP h1 ▸ ⟨b, hb, rfl⟩⟩

/-- **An epicycle is an orbit** (lesson `ehg_epicycles_epispheres`, §2.A):
the products of two mirrors of the pencil carry `A` to every point of its
epicycle, and to no other point. -/
theorem epicycle_orbit {P : Set (X → X)} (hP : IsPencil P) (A : X) :
    epicycle P A = {Z | ∃ a ∈ P, ∃ b ∈ P, b (a A) = Z} := by
  obtain ⟨r, hr, hrA⟩ := (line_of_pencil hP A).1
  ext Z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨r, hr, p, hp, by rw [hrA]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (motion_epicycle hP ha hb ⟨r, hr, hrA⟩).2

/-- **The epicycle of an elliptic pencil is a circle** (§3.B): the images of
`A` in the lines through `O` are the points as far from `O` as `A` is. -/
theorem circle_epicycle (O A : X) :
    epicycle {m : X → X | IsMirror m ∧ m O = O} A =
      {Z | dist O Z = dist O A} := by
  ext Z
  constructor
  · rintro ⟨p, ⟨hp, pO⟩, rfl⟩
    change dist O (p A) = dist O A
    conv_lhs => rw [← pO]
    exact hp.1.dist_eq _ _
  · intro hZ
    by_cases h : A = Z
    · subst h
      obtain ⟨m, hm, hmA⟩ := (line_of_pencil (point_pencil O) A).1
      exact ⟨m, hm, hmA⟩
    · obtain ⟨m, hm, hmA, hZ'⟩ := facts.swap A Z h
      exact ⟨m, ⟨hm, hZ' O (Eq.symm hZ)⟩, hmA⟩

/-- **A line of the pencil and an epicycle** (§3.B; Lučić, Theorem 17.5). If
the pencil has no centre, each of its lines meets each of its epicycles in
exactly one point. A line through the centre `O` meets a circle about `O` in
exactly two points, and `O` is their midpoint. -/
theorem line_meets_epicycle {P : Set (X → X)} (hP : IsPencil P) {m : X → X}
    (hm : m ∈ P) (A : X) :
    ((∀ O, P ≠ {k | IsMirror k ∧ k O = O}) →
      ∃! Z, Z ∈ epicycle P A ∧ m Z = Z) ∧
    ∀ O, P = {k | IsMirror k ∧ k O = O} → A ≠ O → ∃ Z W, Z ≠ W ∧
      dist Z O = dist A O ∧ dist W O = dist A O ∧ dist Z W = 2 * dist A O ∧
      ∀ V, V ∈ epicycle P A ∧ m V = V ↔ V = Z ∨ V = W := by
  have hM := hP.1 m hm
  constructor
  · intro hO
    obtain ⟨⟨r, hr, hrA⟩, -⟩ := line_of_pencil hP A
    have hR := hP.1 r hr
    obtain ⟨n, hn, hnr⟩ : ∃ n ∈ P, n ∘ r ∘ n = m := by
      by_cases h : r = m
      · refine ⟨r, hr, ?_⟩
        rw [← h]
        exact funext fun z => mirror_mirror hR _
      · obtain ⟨n, hN, h1⟩ := swap_lines hR hM
        exact ⟨n, axis_in_pencil hP hr hm h hN
          ((carries_iff hR hM hN).mpr h1), h1⟩
    have hN := hP.1 n hn
    refine ⟨n A, ⟨⟨n, hn, rfl⟩, ?_⟩, ?_⟩
    · rw [← hnr]
      simp only [Function.comp_apply, mirror_mirror hN, hrA]
    · rintro Z ⟨hZ, mZ⟩
      by_contra hne
      have mn : m (n A) = n A := by
        rw [← hnr]
        simp only [Function.comp_apply, mirror_mirror hN, hrA]
      -- the mirror `p` of the pencil that carries `Z` to `n A`
      rw [← epicycle_eq hP (⟨n, hn, rfl⟩ : n A ∈ epicycle P A)] at hZ
      obtain ⟨p, hp, hpZ⟩ := hZ
      have hP' := hP.1 p hp
      have hpZ' : p Z = n A := by rw [← hpZ, mirror_mirror hP']
      have hpm : Perp p m := by
        refine ⟨fun e => hne ?_, (comm_iff hP').mpr ?_⟩
        · rw [← hpZ, e, mn]
        · refine eq_of_two (conj_mirror hM hP') hM hne ?_ ?_ mZ mn
          · simp only [Function.comp_apply, hpZ', mn, hpZ]
          · simp only [Function.comp_apply, hpZ, mZ, hpZ']
      obtain ⟨O, ⟨pO, mO⟩, -⟩ := perp_meet hP' hM hpm
      refine hO O ?_
      exact (one_pencil hP' hM hpm.1).unique ⟨hP, hp, hm⟩
        ⟨point_pencil O, ⟨hP', pO⟩, hM, mO⟩
  · rintro O rfl hAO
    obtain ⟨γ, hγ, hr⟩ := axis_line hM
    obtain ⟨o, rfl⟩ := on_line hr hm.2
    have hd : 0 < dist A (γ o) := dist_pos.mpr hAO
    set d := dist A (γ o) with hd'
    refine ⟨γ (o + d), γ (o - d), fun e => ?_, ?_, ?_, ?_, fun V => ?_⟩
    · have := hγ.injective e
      linarith
    · rw [hγ.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    · rw [hγ.dist_eq, Real.dist_eq, show o - d - o = -d by ring, abs_neg,
        abs_of_pos hd]
    · rw [hγ.dist_eq, Real.dist_eq, show o + d - (o - d) = 2 * d by ring,
        abs_of_pos (by linarith)]
    · rw [circle_epicycle]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨t, rfl⟩ := on_line hr h2
        have h3 : dist (γ o) (γ t) = dist (γ o) A := h1
        rw [hγ.dist_eq, Real.dist_eq, dist_comm (γ o) A, ← hd'] at h3
        rcases abs_eq hd.le |>.mp h3 with h4 | h4
        · right; congr 1; linarith
        · left; congr 1; linarith
      · have h5 : ∀ t, |o - t| = d →
            γ t ∈ {Z | dist (γ o) Z = dist (γ o) A} ∧ m (γ t) = γ t := by
          intro t ht
          refine ⟨?_, on_axis hr t⟩
          change dist (γ o) (γ t) = dist (γ o) A
          rw [hγ.dist_eq, Real.dist_eq, ht, hd', dist_comm]
        rintro (rfl | rfl)
        · exact h5 _ (by
            rw [show o - (o + d) = -d by ring, abs_neg, abs_of_pos hd])
        · exact h5 _ (by rw [show o - (o - d) = d by ring, abs_of_pos hd])

/-- **The foot of a perpendicular** is the nearest point of the line. -/
private theorem foot_dist {n s : X → X} (hn : IsMirror n) (hs : IsMirror s)
    (h : Perp n s) {Z F : X} (hZ : n Z = Z) (nF : n F = F) (sF : s F = F) :
    Metric.infDist Z (axis s) = dist Z F := by
  obtain ⟨γ, hγ, hr⟩ := axis_line hn
  obtain ⟨f, hf⟩ := perp_act hs hn h.symm hγ hr
  obtain ⟨t, rfl⟩ := on_line hr hZ
  obtain ⟨u, rfl⟩ := on_line hr nF
  have hu : u = f := by
    rw [hf] at sF
    have := hγ.injective sF
    linarith
  subst hu
  refine le_antisymm (Metric.infDist_le_dist_of_mem sF) ?_
  refine (Metric.le_infDist ⟨γ u, sF⟩).mpr fun Q hQ => ?_
  have h1 : dist (γ t) (s (γ t)) = 2 * dist (γ t) (γ u) := by
    rw [hf, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      show t - (2 * u - t) = 2 * (t - u) by ring, abs_mul, abs_two]
  have h2 : dist Q (s (γ t)) = dist (γ t) Q := by
    conv_lhs => rw [← show s Q = Q from hQ]
    rw [hs.1.dist_eq, dist_comm]
  have h3 := dist_triangle (γ t) Q (s (γ t))
  rw [h1, h2] at h3
  linarith

/-- **A line is an epicycle** (§3.B; Lučić, §17): the points of the line `s`
form the epicycle of each of them in the pencil of the perpendiculars of `s`.
-/
theorem line_epicycle {s : X → X} (hs : IsMirror s) {A : X} (hA : s A = A) :
    epicycle {m | IsMirror m ∧ Perp m s} A = axis s := by
  ext Z
  constructor
  · rintro ⟨p, ⟨hp, pp⟩, rfl⟩
    have h := congrFun pp.2 A
    simp only [Function.comp_apply, hA] at h
    exact h.symm
  · intro hZ
    change s Z = Z at hZ
    by_cases hAZ : A = Z
    · obtain ⟨p, hp, pp, pA⟩ := (one_perp hs A).exists
      exact ⟨p, ⟨hp, pp⟩, by rw [pA, hAZ]⟩
    · obtain ⟨p, ⟨hp, hpA⟩, huniq⟩ := (bisector hAZ).1
      refine ⟨p, ⟨hp, fun e => hAZ ?_, ((comm_iff hs).mpr (huniq _
        ⟨conj_mirror hp hs, ?_⟩)).symm⟩, hpA⟩
      · rw [← hpA, e, hA]
      · simp only [Function.comp_apply, hA, hpA, hZ]

/-- **A line and an epicycle that is not a line share at most two points**
(Lučić, Theorem 17.3): if three points of an epicycle lie on the line `s`, the
epicycle is the line `s`. -/
theorem line_and_epicycle {P : Set (X → X)} (hP : IsPencil P) {s : X → X}
    (hs : IsMirror s) {X₁ A B C : X} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h : A ∈ epicycle P X₁ ∧ B ∈ epicycle P X₁ ∧ C ∈ epicycle P X₁)
    (hA : s A = A) (hB : s B = B) (hC : s C = C) :
    epicycle P X₁ = axis s := by
  have e := line_epicycle hs hA
  rw [← e]
  exact two_epicycles hP (perp_pencil hs) hAB hAC hBC h
    (by rw [e]; exact ⟨hA, hB, hC⟩)

/-- **The epicycle of a hyperbolic pencil is an equidistant curve** (§3.B;
Lučić, §17). The points as far from the line `s` as `A` is form two epicycles
of the pencil of the lines perpendicular to `s`: the one of `A`, and on the
other side of `s` the one of its mirror image. -/
theorem equidistant_epicycle {s : X → X} (hs : IsMirror s) (A : X) :
    {Z | Metric.infDist Z (axis s) = Metric.infDist A (axis s)} =
      epicycle {m | IsMirror m ∧ Perp m s} A ∪
        epicycle {m | IsMirror m ∧ Perp m s} (s A) := by
  have keep : ∀ {m : X → X}, IsMirror m → m '' axis s = axis s → ∀ Z,
      Metric.infDist (m Z) (axis s) = Metric.infDist Z (axis s) := by
    intro m hm h Z
    conv_lhs => rw [← h]
    exact Metric.infDist_image hm.1
  have sA : Metric.infDist (s A) (axis s) = Metric.infDist A (axis s) :=
    keep hs ((carries_iff hs hs hs).mpr (funext fun z => by
      simp only [Function.comp_apply, mirror_mirror hs])) A
  ext Z
  constructor
  · intro hZ
    -- the perpendiculars of `s` through `Z` and through `A`, and their feet
    obtain ⟨n, hn, pn, nZ⟩ := (one_perp hs Z).exists
    obtain ⟨a, ha, pa, aA⟩ := (one_perp hs A).exists
    obtain ⟨F, ⟨nF, sF⟩, -⟩ := perp_meet hn hs pn
    obtain ⟨G, ⟨aG, sG⟩, -⟩ := perp_meet ha hs pa
    have hd : dist Z F = dist A G := by
      rw [← foot_dist hn hs pn nZ nF sF, ← foot_dist ha hs pa aA aG sG]
      exact hZ
    -- a mirror `p` perpendicular to `s` that carries `G` to `F`
    obtain ⟨p, hp, pp, pG⟩ : ∃ p, IsMirror p ∧ Perp p s ∧ p G = F := by
      by_cases hGF : G = F
      · exact ⟨a, ha, pa, by rw [aG, hGF]⟩
      · obtain ⟨p, ⟨hp, hpG⟩, huniq⟩ := (bisector hGF).1
        refine ⟨p, hp, ⟨fun e => hGF ?_, ((comm_iff hs).mpr (huniq _
          ⟨conj_mirror hp hs, ?_⟩)).symm⟩, hpG⟩
        · rw [← hpG, e, sG]
        · simp only [Function.comp_apply, sG, hpG, sF]
    have hpn : p ∘ a ∘ p = n := by
      have h1 := conj_mirror ha hp
      have h2 := fourth_line (perp_pencil hs) (a := p) (b := a) (c := p)
        ⟨hp, pp⟩ ⟨ha, pa⟩ ⟨hp, pp⟩
      refine perp_unique hs h1 hn h2.2 pn (A := F) ?_ nF
      simp only [Function.comp_apply, ← pG, mirror_mirror hp, aG]
    have npA : n (p A) = p A := by
      rw [← hpn]
      simp only [Function.comp_apply, mirror_mirror hp, aA]
    have hd' : dist (p A) F = dist Z F := by rw [hd, ← pG, hp.1.dist_eq]
    -- two points of the line `n` at one distance from `F`
    obtain ⟨γ, hγ, hr⟩ := axis_line hn
    obtain ⟨f, hf⟩ := perp_act hs hn pn.symm hγ hr
    obtain ⟨t, ht⟩ := on_line hr nZ
    obtain ⟨u, hu⟩ := on_line hr npA
    obtain ⟨w, hw⟩ := on_line hr nF
    have hwf : w = f := by
      rw [← hw, hf] at sF
      have := hγ.injective sF
      linarith
    rw [← ht, ← hu, ← hw, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      hwf] at hd'
    rcases abs_eq_abs.mp hd' with h1 | h1
    · refine .inl ⟨p, ⟨hp, pp⟩, ?_⟩
      rw [← ht, ← hu]; congr 1; linarith
    · refine .inr ⟨p, ⟨hp, pp⟩, ?_⟩
      have := congrFun pp.2 A
      simp only [Function.comp_apply] at this
      rw [this, ← hu, hf, ← ht]; congr 1; linarith
  · have key : ∀ {B : X}, Z ∈ epicycle {m : X → X | IsMirror m ∧ Perp m s} B →
        Metric.infDist Z (axis s) = Metric.infDist B (axis s) := by
      rintro B ⟨p, ⟨hp, pp⟩, rfl⟩
      exact keep hp ((perp_iff hp hs).mp pp).2 B
    rintro (h | h)
    · exact key h
    · exact (key h).trans sA

/-! ### Bisectors and orthocentres -/

/-- If the end `U` of a segment is nearer to `K` and the end `V` nearer to the
mirror image of `K`, the segment crosses the mirror. -/
private theorem crossing {p : X → X} (hp : IsMirror p) {K U V : X}
    (hK : p K ≠ K) (hU : dist U K ≤ dist U (p K))
    (hV : dist V (p K) ≤ dist V K) :
    ∃ Z, p Z = Z ∧ dist U Z + dist Z V = dist U V := by
  obtain ⟨s, γ, -, hγ, -, h0, h1⟩ := line_through U V
  have hc : Continuous fun t => dist (γ t) K - dist (γ t) (p K) := by
    have := hγ.continuous
    fun_prop
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ : (0 : ℝ) ∈
      (fun t => dist (γ t) K - dist (γ t) (p K)) '' Set.Icc 0 (dist U V) := by
    refine intermediate_value_Icc dist_nonneg hc.continuousOn ⟨?_, ?_⟩
    · change dist (γ 0) K - dist (γ 0) (p K) ≤ 0
      rw [h0]; linarith
    · change 0 ≤ dist (γ (dist U V)) K - dist (γ (dist U V)) (p K)
      rw [h1]; linarith
  refine ⟨γ t, (Set.ext_iff.mp ((bisector (Ne.symm hK)).2 p hp rfl) _).mpr
    (sub_eq_zero.mp ht), ?_⟩
  have e1 : dist U (γ t) = t := by
    rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg t0]
  have e2 : dist (γ t) V = dist U V - t := by
    conv_lhs => rw [← h1]
    rw [hγ.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  rw [e1, e2]
  ring

/-- **The bisector of an angle** (§3.B; Lučić, §16): exactly one mirror keeps
`A` and carries the leg `A B` of the angle onto the leg `A C`. -/
theorem one_bisector {A B C : X} (tri : Triangle A B C) :
    ∃! p, IsMirror p ∧ p A = A ∧ p '' ray A B = ray A C := by
  obtain ⟨hAB, hAC, -⟩ := tri_ne tri
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := segment_transport hAC A B
  have hAD : A ≠ D := fun e => hAB (dist_eq_zero.mp (by
    rw [← hd, ← e, dist_self]))
  have hBD : B ≠ D := fun e => by
    obtain ⟨s, hs, sA, sC⟩ := some_line A C
    exact tri ⟨s, hs, sA, on_ray hAC (e ▸ hD) hs sA sC, sC⟩
  obtain ⟨p, ⟨hp, hpB⟩, huniq⟩ := (bisector hBD).1
  have pA : p A = A := (Set.ext_iff.mp ((bisector hBD).2 p hp hpB) A).mpr
    hd.symm
  refine ⟨p, ⟨hp, pA, ?_⟩, ?_⟩
  · have := image_ray (equiv hp) A B
    change p '' ray A B = ray (p A) (p B) at this
    rw [this, pA, hpB, ray_eq hAC hD hAD]
  · rintro q ⟨hq, qA, h⟩
    refine huniq q ⟨hq, ray_unique hAC (h ▸ ⟨B, mem_ray A B, rfl⟩) hD ?_⟩
    rw [hd]
    conv_lhs => rw [← qA]
    exact hq.1.dist_eq _ _

/-- A bisector carries a point of one leg to the point of the other leg at the
same distance. -/
private theorem leg {p : X → X} (hp : IsMirror p) {A B C Z W : X}
    (hAC : A ≠ C) (pA : p A = A ∧ p '' ray A B = ray A C) (hZ : Z ∈ ray A B)
    (hW : W ∈ ray A C) (e : dist A Z = dist A W) : p Z = W :=
  ray_unique hAC (pA.2 ▸ ⟨Z, hZ, rfl⟩) hW (by
    rw [← e]
    conv_lhs => rw [← pA.1]
    exact hp.1.dist_eq _ _)

/-- The point of the segment `A B` at the distance `x` from `A`. -/
private theorem lay_off {A B : X} (h : A ≠ B) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ dist A B) : ∃ T, T ∈ ray A B ∧ T ∈ ray B A ∧ dist A T = x ∧
      dist B T = dist A B - x := by
  obtain ⟨s, γ, -, hγ, -, -, e1, hd, hray⟩ := ray_line h
  have e2 : dist B (γ x) = dist A B - x := by
    conv_lhs => rw [← e1]
    rw [hγ.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  refine ⟨γ x, (hray _).mpr ⟨x, h0, rfl⟩, .inl ?_, hd x h0, e2⟩
  rw [e2, dist_comm _ A, hd x h0, dist_comm B A]
  ring

omit [AbsolutePlane X] in
/-- A point of a ray and the end of the ray. -/
private theorem ray_dist {A B Z : X} (h : Z ∈ ray A B) :
    dist Z B ≤ |dist A Z - dist A B| := by
  rcases h with h | h
  · rw [← h, sub_add_cancel_left, abs_neg]
    exact le_abs_self _
  · rw [← h, add_sub_cancel_left, dist_comm]
    exact le_abs_self _

/-- **The bisectors of a triangle meet** (§3.B; Lučić, Theorem 16.3), in every
absolute plane: the bisectors `p`, `q`, `r` of the inner angles at `A`, `B`,
`C` have exactly one common point. (The product of the three mirrors keeps the
point where the inscribed circle touches the side `A C`.) -/
theorem angle_bisectors {A B C : X} (tri : Triangle A B C) {p q r : X → X}
    (hp : IsMirror p) (hq : IsMirror q) (hr : IsMirror r)
    (pA : p A = A ∧ p '' ray A B = ray A C)
    (qB : q B = B ∧ q '' ray B C = ray B A)
    (rC : r C = C ∧ r '' ray C A = ray C B) :
    ∃! I, p I = I ∧ q I = I ∧ r I = I := by
  obtain ⟨hAB, hAC, hBC⟩ := tri_ne tri
  have i1 := dist_triangle B A C
  have i2 := dist_triangle A B C
  have i3 := dist_triangle A C B
  rw [dist_comm B A] at i1
  rw [dist_comm C B] at i3
  -- the points where the inscribed circle touches the sides
  obtain ⟨T, a1, c1, d1, d1'⟩ := lay_off hAC
    (x := (dist A B + dist A C - dist B C) / 2) (by linarith) (by linarith)
  obtain ⟨S, a2, b2, d2, d2'⟩ := lay_off hAB
    (x := (dist A B + dist A C - dist B C) / 2) (by linarith) (by linarith)
  obtain ⟨R, b3, c3, d3, d3'⟩ := lay_off hBC
    (x := (dist A B + dist B C - dist A C) / 2) (by linarith) (by linarith)
  have e1 : p S = T := leg hp hAC pA a2 a1 (by rw [d1, d2])
  have e2 : q R = S := leg hq hAB.symm qB b3 b2 (by rw [d3, d2']; ring)
  have e3 : r T = R := leg hr hBC.symm rC c1 c3 (by rw [d1', d3']; ring)
  have f1 : p T = S := by rw [← e1, mirror_mirror hp]
  have f2 : q S = R := by rw [← e2, mirror_mirror hq]
  have f3 : r R = T := by rw [← e3, mirror_mirror hr]
  have hm : IsMirror (r ∘ q ∘ p) :=
    three_with_point hp hq hr (O := T) (by rw [f1, f2, f3])
  -- the bisector at `A` meets the side `B C`
  have off : ∀ {Z : X}, Z ∈ ray A C → A ≠ Z → p Z ≠ Z := by
    intro Z hZ hAZ h
    obtain ⟨s, hs, sA, sC⟩ := some_line A C
    have sZ := on_ray hAC hZ hs sA sC
    have e : p = s := eq_of_two hp hs hAZ pA.1 h sA sZ
    have hB : p B ∈ ray A C := pA.2 ▸ ⟨B, mem_ray A B, rfl⟩
    have h1 : s (p B) = p B := on_ray hAC hB hs sA sC
    rw [← e, mirror_mirror hp] at h1
    exact tri ⟨s, hs, sA, by rw [← e]; exact h1.symm, sC⟩
  have hpB : p B ∈ ray A C := pA.2 ▸ ⟨B, mem_ray A B, rfl⟩
  have dpB : dist A (p B) = dist A B := by
    conv_lhs => rw [← pA.1]
    exact hp.1.dist_eq _ _
  have pB : p B ≠ B := fun h => off hpB
    (fun e => hAB (dist_eq_zero.mp (by rw [← dpB, ← e, dist_self])))
    (by rw [h, h])
  obtain ⟨D, pD, hD⟩ := crossing hp (K := B) (U := B) (V := C) pB
    (by rw [dist_self]; exact dist_nonneg) (by
      have h1 := ray_dist hpB
      rw [dpB] at h1
      rw [dist_comm C (p B), dist_comm C B]
      exact h1.trans (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hBD : B ≠ D := fun e => pB (by rw [e]; exact pD)
  -- the bisector at `B` meets the segment `D A`
  have hqD : q D ∈ ray B A := qB.2 ▸ ⟨D, .inl hD, rfl⟩
  have dqD : dist B (q D) = dist B D := by
    conv_lhs => rw [← qB.1]
    exact hq.1.dist_eq _ _
  have qD : q D ≠ D := fun h => by
    rw [h] at hqD
    obtain ⟨s, hs, sB, sC⟩ := some_line B C
    obtain ⟨n, hn, nB, nA⟩ := some_line B A
    have h1 := on_ray hBC (.inl hD) hs sB sC
    have h2 := on_ray hAB.symm hqD hn nB nA
    rw [← eq_of_two hs hn hBD sB h1 nB h2] at nA
    exact tri ⟨s, hs, nA, sB, sC⟩
  obtain ⟨I, qI, hI⟩ := crossing hq (K := D) (U := D) (V := A) qD
    (by rw [dist_self]; exact dist_nonneg) (by
      have h1 := ray_dist hqD
      rw [dqD] at h1
      rw [dist_comm A (q D), dist_comm A D]
      refine h1.trans (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [dist_triangle B D A]
      · linarith [dist_triangle B A D, dist_comm A D])
  have pI : p I = I := facts.between D A I hI p hp pD pA.1
  have hpq : p ≠ q := fun h => pB (by rw [h]; exact qB.1)
  have : r ∈ {m : X → X | IsMirror m ∧ m I = I} := by
    rw [pencil_eq (point_pencil I) (a := p) (b := q) ⟨hp, pI⟩ ⟨hq, qI⟩ hpq]
    exact ⟨hr, hm⟩
  refine ⟨I, ⟨pI, qI, this.2⟩, fun K hK => ?_⟩
  by_contra hKI
  exact hpq (eq_of_two hp hq hKI hK.1 pI hK.2.1 qI)

/-- On the line `a`, perpendicular to `p`, the point nearer to the foot is
nearer to each point of `p`. -/
private theorem nearer {p a : X → X} (hp : IsMirror p) (ha : IsMirror a)
    (h : Perp p a) {γ : ℝ → X} (hγ : Isometry γ) (hr : Set.range γ = axis a)
    {u : ℝ} (hu : ∀ t, p (γ t) = γ (2 * u - t)) {A : X} (pA : p A = A)
    {t t' : ℝ} (htt : |t' - u| < |t - u|) :
    dist A (γ t') < dist A (γ t) := by
  -- both points on one side of the foot
  have flip : ∀ t, dist A (γ t) = dist A (γ (u + |t - u|)) := fun t => by
    rcases abs_cases (t - u) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · congr 2; ring
    · rw [show u + -(t - u) = 2 * u - t by ring, ← hu]
      conv_rhs => rw [← pA]
      exact (hp.1.dist_eq _ _).symm
  rw [flip t, flip t']
  set d := |t - u|
  set d' := |t' - u| with hd'
  have d0 : 0 ≤ d' := abs_nonneg _
  by_contra! hle
  have hK : γ (u + d') ≠ γ (u + d) := fun e => by
    have := hγ.injective e
    linarith
  obtain ⟨m, hm, hmK, hZ⟩ := facts.swap _ _ hK
  have pO : p (γ u) = γ u := by rw [hu]; congr 1; ring
  have e1 : dist (γ u) (γ (u + d')) = d' := by
    rw [hγ.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg,
      abs_of_nonneg d0]
  have e2 : dist (γ u) (γ (u + d)) = d := by
    rw [hγ.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (d0.trans htt.le)]
  obtain ⟨Z, mZ, hZ'⟩ := crossing hm (K := γ (u + d')) (U := γ u) (V := A)
    (by rw [hmK]; exact hK.symm) (by rw [hmK, e1, e2]; exact htt.le)
    (by rw [hmK]; exact hle)
  have pZ : p Z = Z := facts.between _ _ Z hZ' p hp pO pA
  have hax := on_axis hr
  have hma : Perp m a := by
    refine ⟨fun e => hK ?_, (comm_iff hm).mpr (eq_of_two (conj_mirror ha hm)
      ha hK ?_ ?_ (hax _) (hax _))⟩
    · rw [← hmK, e, hax]
    · simp only [Function.comp_apply, hmK, hax]
      rw [← hmK, mirror_mirror hm]
    · rw [← hmK]
      simp only [Function.comp_apply, mirror_mirror hm, hax]
  refine not_point_and_perp hp hm ha (fun e => ?_) h hma Z ⟨pZ, mZ⟩
  have : dist (γ u) (γ (u + d')) = dist (γ u) (γ (u + d)) := by
    rw [← hmK, ← e]
    conv_rhs => rw [← pO]
    exact (hp.1.dist_eq _ _).symm
  rw [e1, e2] at this
  exact htt.ne this

/-- **An angle that is not obtuse** (§3.B), told by chords. Let `A` be the
midpoint of `B B'`. The angle `B A C` is at most as large as its neighbour
`B' A C` when `C B ≤ C B'`; with `=` it is a right angle (`right_angle`), with
`<` it is acute. -/
def NotObtuse {Y : Type*} [MetricSpace Y] (B A C : Y) : Prop :=
  ∀ B', dist A B' = dist A B → dist B B' = 2 * dist A B →
    dist C B ≤ dist C B'

/-- The half-turn about `A` carries `Z` to the point `W` with the midpoint `A`
of `Z W`. -/
private theorem antipode {A Z W : X} (hAZ : A ≠ Z) {k l : X → X}
    (hk : IsMirror k) (hl : IsMirror l) (hlk : Perp l k) (kA : k A = A)
    (lA : l A = A) (h1 : dist A W = dist A Z) (h2 : dist Z W = 2 * dist A Z) :
    k (l Z) = W := by
  have hZW : Z ≠ W := fun e => hAZ (dist_eq_zero.mp (by
    rw [e, dist_self] at h2; rw [e]; linarith))
  obtain ⟨n, hn, nZ, nW⟩ := some_line Z W
  have nA : n A = A := facts.between Z W A (by
    rw [dist_comm Z A, h1, h2]; ring) n hn nZ nW
  obtain ⟨m, hm, hmZ, h0⟩ := facts.swap Z W hZW
  have mA : m A = A := h0 A h1.symm
  have mW : m W = Z := by rw [← hmZ, mirror_mirror hm]
  have hnm : Perp n m := by
    refine Perp.symm ⟨fun e => hZW ?_, (comm_iff hm).mpr (eq_of_two
      (conj_mirror hn hm) hn hZW ?_ ?_ nZ nW)⟩
    · rw [← hmZ, e, nZ]
    · simp only [Function.comp_apply, hmZ, nW, mW]
    · simp only [Function.comp_apply, hmZ, nZ, mW]
  have := congrFun (half_turn hl hk hn hm hlk hnm lA kA nA mA) Z
  simp only [Function.comp_apply] at this
  rw [this, nZ, hmZ]

/-- The two legs of an angle play the same part. -/
private theorem NotObtuse.swap {A B C : X} (hAB : A ≠ B) (hAC : A ≠ C)
    (h : NotObtuse B A C) : NotObtuse C A B := by
  intro C' h1 h2
  obtain ⟨s, γ, hs, hγ, hr, h0, hB⟩ := line_through A B
  -- `B'` is the point beyond `A`
  set B' := γ (-dist A B) with hB'
  have h3 : dist A B' = dist A B := by
    conv_lhs => rw [← h0]
    rw [hB', hγ.dist_eq, Real.dist_eq, zero_sub, neg_neg,
      abs_of_nonneg dist_nonneg]
  have h4 : dist B B' = 2 * dist A B := by
    conv_lhs => rw [← hB]
    rw [hB', hγ.dist_eq, Real.dist_eq, sub_neg_eq_add, ← two_mul,
      abs_of_nonneg (by positivity)]
  have hAB' : A ≠ B' := fun e => hAB (dist_eq_zero.mp (by
    rw [← h3, ← e, dist_self]))
  obtain ⟨l, ⟨hl, lA⟩, -⟩ := (line_of_pencil (point_pencil A) A).1
  obtain ⟨k, hk, pk, kA⟩ := (one_perp hl A).exists
  have e1 := antipode hAC hk hl pk.symm kA lA h1 h2
  have e2 := antipode hAB' hk hl pk.symm kA lA h3.symm (by
    rw [dist_comm, h4, h3])
  have h5 := h B' h3 h4
  have h6 : dist C B' = dist C' B := by
    rw [← e1, ← e2, hk.1.dist_eq, hl.1.dist_eq]
  rw [h6] at h5
  rwa [dist_comm B C, dist_comm B C']

/-- The foot of an altitude lies on the side if the two angles at the side are
not obtuse. -/
private theorem foot_between {A B C D : X} {a p : X → X} (hBC : B ≠ C)
    (ha : IsMirror a) (hp : IsMirror p) (h : Perp p a) (aB : a B = B)
    (aC : a C = C) (pA : p A = A) (aD : a D = D) (pD : p D = D)
    (oB : NotObtuse C B A) (oC : NotObtuse B C A) :
    dist B D + dist D C = dist B C := by
  obtain ⟨n, γ, hn, hγ, hr, h0, h1⟩ := line_through B C
  have hna : n = a := eq_of_two hn ha hBC (by rw [← h0]; exact on_axis hr 0)
    (by rw [← h1]; exact on_axis hr _) aB aC
  rw [hna] at hr
  obtain ⟨u, hu⟩ := perp_act hp ha h hγ hr
  obtain ⟨v, rfl⟩ := on_line hr aD
  have hv : v = u := by
    rw [hu] at pD
    have := hγ.injective pD
    linarith
  subst hv
  have d0 : 0 < dist B C := dist_pos.mpr hBC
  have hB : ∀ t, dist B (γ t) = |t| := fun t => by
    conv_lhs => rw [← h0]
    rw [hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  have hC : ∀ t, dist C (γ t) = |dist B C - t| := fun t => by
    conv_lhs => rw [← h1]
    rw [hγ.dist_eq, Real.dist_eq]
  set d := dist B C with hd
  have u0 : 0 ≤ v := by
    by_contra! hv
    have h2 := oB (γ (-d)) (by rw [hB, abs_neg, abs_of_pos d0])
      (by rw [hC, sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)])
    refine h2.not_gt ?_
    conv_rhs => rw [← h1]
    refine nearer hp ha h hγ hr hu pA ?_
    rw [abs_of_pos (show 0 < d - v by linarith)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have u1 : v ≤ d := by
    by_contra! hv
    have h2 := oC (γ (2 * d)) (by
      rw [hC, dist_comm C B, ← hd, show d - 2 * d = -d by ring, abs_neg,
        abs_of_pos d0]) (by
      rw [hB, dist_comm C B, ← hd, abs_of_pos (by linarith)])
    refine h2.not_gt ?_
    conv_rhs => rw [← h0]
    refine nearer hp ha h hγ hr hu pA ?_
    rw [zero_sub, abs_neg, abs_of_pos (show 0 < v by linarith)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [hB, dist_comm _ C, hC, abs_of_nonneg u0, abs_of_nonneg (by linarith)]
  ring

/-- The altitudes from two vertices are different lines, and the third one
passes through their common point. -/
private theorem third_altitude {A B C H : X} (tri : Triangle A B C)
    {a b c p q r : X → X} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (hp : IsMirror p) (hq : IsMirror q) (hr : IsMirror r)
    (hA : b A = A ∧ c A = A) (hB : c B = B ∧ a B = B) (hC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (rC : r C = C ∧ Perp r c) (pH : p H = H) (qH : q H = H) :
    ∃! H, p H = H ∧ q H = H ∧ r H = H := by
  have hpq : p ≠ q := fun e => by
    have h1 : p = c := eq_of_two hp hc (tri_ne tri).1 pA.1 (by
      rw [e]; exact qB.1) hA.2 hB.1
    have h2 : a = b := perp_unique hp ha hb pA.2.symm (e ▸ qB.2.symm) hC.1
      hC.2
    exact tri ⟨a, ha, h2 ▸ hA.1, hB.2, hC.1⟩
  obtain ⟨P, hP, h1, h2, h3⟩ :=
    altitudes_pencil tri ha hb hc hp hq hr hA hB hC pA qB rC
  have : r ∈ {m : X → X | IsMirror m ∧ m H = H} := by
    rw [pencil_eq (point_pencil H) (a := p) (b := q) ⟨hp, pH⟩ ⟨hq, qH⟩ hpq]
    exact ⟨hr, hP.2.1 p h1 q h2 r h3⟩
  refine ⟨H, ⟨pH, qH, this.2⟩, fun K hK => ?_⟩
  by_contra hKH
  exact hpq (eq_of_two hp hq hKH hK.1 pH hK.2.1 qH)

/-- **A triangle without an obtuse angle has an orthocentre** (§3.B; Lučić,
p. 129), in every absolute plane: its altitudes `p`, `q`, `r` have exactly one
common point. So only an obtuse triangle can have altitudes that do not meet.
-/
theorem orthocentre {A B C : X} (tri : Triangle A B C) {a b c p q r : X → X}
    (ha : IsMirror a) (hb : IsMirror b) (hc : IsMirror c) (hp : IsMirror p)
    (hq : IsMirror q) (hr : IsMirror r) (hA : b A = A ∧ c A = A)
    (hB : c B = B ∧ a B = B) (hC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (rC : r C = C ∧ Perp r c) (oA : NotObtuse B A C) (oB : NotObtuse C B A)
    (oC : NotObtuse A C B) : ∃! H, p H = H ∧ q H = H ∧ r H = H := by
  obtain ⟨hAB, hAC, hBC⟩ := tri_ne tri
  obtain ⟨D, ⟨pD, aD⟩, -⟩ := perp_meet hp ha pA.2
  obtain ⟨E, ⟨qE, bE⟩, -⟩ := perp_meet hq hb qB.2
  have f1 := foot_between hBC ha hp pA.2 hB.2 hC.1 pA.1 aD pD oB
    (oC.swap hAC.symm hBC.symm)
  have f2 := foot_between hAC.symm hb hq qB.2 hC.2 hA.1 qB.1 bE qE oC
    (oA.swap hAB hAC)
  have iso : ∀ {Z W : X}, p Z = Z → dist Z (p W) = dist Z W := by
    intro Z W hZ
    conv_lhs => rw [← hZ]
    exact hp.1.dist_eq _ _
  obtain ⟨H, pH, qH⟩ : ∃ H, p H = H ∧ q H = H := by
    by_cases pC : p C = C
    · -- the right angle at `C`: the altitudes are the legs
      have e1 : p = b := eq_of_two hp hb hAC pA.1 pC hA.1 hC.2
      have e2 : q = a := perp_unique hb hq ha qB.2 (e1 ▸ pA.2.symm) qB.1 hB.2
      exact ⟨C, pC, e2 ▸ hC.1⟩
    · obtain ⟨H, pH, hH⟩ := crossing hp (K := C) (U := E) (V := B) pC (by
        have h1 := dist_triangle A E (p C)
        rw [iso pA.1] at h1
        linarith [dist_comm C E, dist_comm E A, dist_comm C A]) (by
        have h1 := dist_triangle B D (p C)
        rw [iso pD] at h1
        linarith)
      exact ⟨H, pH, facts.between E B H hH q hq qE qB.1⟩
  exact third_altitude tri ha hb hc hp hq hr hA hB hC pA qB rC pH qH

/-- If `J` moves one point as the half-turn about `D` does, the line of the
midpoints of `J` passes through `D`. -/
private theorem mid_on {a p s J : X → X} (ha : IsMirror a) (hp : IsMirror p)
    (pa : Perp p a) {D : X} (aD : a D = D) (pD : p D = D)
    (h : ∀ Z M, dist Z M = dist Z (J Z) / 2 →
      dist M (J Z) = dist Z (J Z) / 2 → s M = M)
    {Z : X} (hZ : J Z = a (p Z)) : s D = D := by
  obtain ⟨h1, h2⟩ := point_mirror hp ha pa pD aD Z
  refine h Z D ?_ ?_ <;> rw [hZ, h2]
  · ring
  · rw [← h1]; ring

/-- The mirrors in the sides `a`, `b`, `c` of a triangle make a glide
reflection along the line of the feet `D` on `a` and `F` on `c`. -/
private theorem sides_axis {A C D F : X} {a b c p r s : X → X}
    (ha : IsMirror a) (hb : IsMirror b) (hc : IsMirror c) (hp : IsMirror p)
    (hr : IsMirror r) (hA : b A = A ∧ c A = A) (hC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (rC : r C = C ∧ Perp r c)
    (hD : a D = D ∧ p D = D) (hF : c F = F ∧ r F = F)
    (h : ∀ Z M, dist Z M = dist Z (c (b (a Z))) / 2 →
      dist M (c (b (a Z))) = dist Z (c (b (a Z))) / 2 → s M = M) :
    s D = D ∧ s F = F := by
  constructor
  · -- `c b p` is a line through `A`
    have hv := three_with_point (O := A) hp hb hc (by rw [pA.1, hA.1, hA.2])
    obtain ⟨-, -, Q, -, -, hQ, -⟩ := id hv
    simp only [Function.comp_apply] at hQ
    refine mid_on (J := fun z => c (b (a z))) ha hp pA.2 hD.1 hD.2 h
      (Z := a (p Q)) ?_
    have e := congrFun pA.2.2 (p Q)
    simp only [Function.comp_apply] at e
    change c (b (a (a (p Q)))) = a (p (a (p Q)))
    rw [mirror_mirror ha, hQ, e, mirror_mirror hp, mirror_mirror ha]
  · -- `r b a` is a line through `C`
    have hw := three_with_point (O := C) ha hb hr (by rw [hC.1, hC.2, rC.1])
    obtain ⟨-, -, Z, -, -, hZ, -⟩ := id hw
    have e := congrArg r hZ
    simp only [Function.comp_apply, mirror_mirror hr] at e
    refine mid_on (J := fun z => c (b (a z))) hc hr rC.2 hF.1 hF.2 h
      (Z := Z) ?_
    rw [e]

/-- **The altitude and the side bisect the lines of the feet** (§3.B; Lučić,
p. 129), in every absolute plane and for every triangle. Let `D`, `E`, `F` be
the feet of the altitudes `p`, `q`, `r` on the sides `a`, `b`, `c`. The mirror
in the altitude `p`, and the mirror in the side `a` too, carries the line
`D E` to the line `D F`. The reason: `S_c S_b S_a` is a glide reflection along
`D F`, and `S_p` turns it into `S_b S_c S_a`, a glide reflection along `D E`.
-/
theorem feet_lines {A B C : X} {a b c p q r : X → X} (ha : IsMirror a)
    (hb : IsMirror b) (hc : IsMirror c) (hp : IsMirror p) (hq : IsMirror q)
    (hr : IsMirror r) (hA : b A = A ∧ c A = A) (hB : c B = B ∧ a B = B)
    (hC : a C = C ∧ b C = C) (pA : p A = A ∧ Perp p a)
    (qB : q B = B ∧ Perp q b) (rC : r C = C ∧ Perp r c) {D E F : X}
    (hD : a D = D ∧ p D = D) (hE : b E = E ∧ q E = E)
    (hF : c F = F ∧ r F = F) (hDE : D ≠ E) (hDF : D ≠ F) {l k : X → X}
    (hl : IsMirror l) (hk : IsMirror k) (lDE : l D = D ∧ l E = E)
    (kDF : k D = D ∧ k F = F) :
    p '' axis l = axis k ∧ a '' axis l = axis k := by
  obtain ⟨s, hs, h1⟩ := chasles_hjelmslev ha hb hc rfl
  obtain ⟨sD, sF⟩ := sides_axis ha hb hc hp hr hA hC pA rC hD hF h1
  obtain rfl : s = k := eq_of_two hs hk hDF sD sF kDF.1 kDF.2
  -- `p (b c a) = (c b a) p`
  have e1 := (every_order hp hb hc
    (three_with_point (O := A) hp hb hc (by rw [pA.1, hA.1, hA.2]))).1
  have e2 : ∀ Z, c (b (a (p Z))) = p (b (c (a Z))) := fun Z => by
    have h3 := congrFun e1 (a Z)
    have h4 := congrFun pA.2.2 Z
    simp only [Function.comp_apply] at h3 h4
    rw [← h4, h3]
  have h2 := sides_axis (s := p ∘ s ∘ p) ha hc hb hp hq hA.symm hB.symm pA
    qB hD hE (fun Z M h3 h4 => by
      have h5 : s (p M) = p M := by
        refine h1 (p Z) (p M) ?_ ?_ <;> simp only [Function.comp_apply] <;>
          rw [e2, hp.1.dist_eq, hp.1.dist_eq] <;> assumption
      simp only [Function.comp_apply]
      rw [h5, mirror_mirror hp])
  have e3 : p ∘ s ∘ p = l := eq_of_two (conj_mirror hs hp) hl hDE h2.1 h2.2
    lDE.1 lDE.2
  have e4 : p ∘ l ∘ p = s := by
    rw [← e3]
    funext z
    simp only [Function.comp_apply, mirror_mirror hp]
  refine ⟨(carries_iff hl hs hp).mpr e4, (carries_iff hl hs ha).mpr ?_⟩
  -- the half-turn about `D` keeps the line `l`
  obtain ⟨n, hn, pn, nD⟩ := (one_perp hl D).exists
  have e5 := half_turn hp ha hl hn pA.2 pn.symm hD.2 hD.1 lDE.1 nD
  rw [← e4]
  funext z
  have x1 := congrFun e5 (p z)
  have x2 := congrFun e5 (l (p z))
  have x3 := congrFun pn.2 (l (p z))
  simp only [Function.comp_apply, mirror_mirror hp, mirror_mirror hl]
    at x1 x2 x3 ⊢
  rw [x1, ← x3, ← x2, mirror_mirror ha]

/-- A ray that starts on the line `a` stays on one side of it. -/
private theorem same_side {a : X → X} (ha : IsMirror a) {K D F G : X}
    (aD : a D = D) (aF : a F ≠ F) (hG : G ∈ ray D F) (hDG : D ≠ G)
    (h : dist F K < dist F (a K)) : dist G K < dist G (a K) := by
  by_contra! hle
  have hDF : D ≠ F := fun e => aF (e ▸ aD)
  have aK : a K ≠ K := fun e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨Z, aZ, hZ⟩ := crossing ha (K := K) (U := F) (V := G) aK h.le hle
  obtain ⟨k, hk, kD, kF⟩ := some_line D F
  have kZ := facts.between F G Z hZ k hk kF (on_ray hDF hG hk kD kF)
  have hZD : Z = D := by
    by_contra hne
    exact aF (by rw [eq_of_two ha hk hne aZ aD kZ kD]; exact kF)
  rw [hZD, dist_comm F D] at hZ
  rcases hG with hG | hG
  · rw [dist_comm G F] at hG
    exact hDG (dist_eq_zero.mp (by linarith))
  · exact hDF (dist_eq_zero.mp (by linarith))

/-- If the foot of an altitude is a vertex, the angle there is right, and the
next foot is the same vertex. -/
private theorem foot_vertex {A B C D : X} {a b p q : X → X} (ha : IsMirror a)
    (hb : IsMirror b) (hp : IsMirror p) (hq : IsMirror q) (hBC : B ≠ C)
    (hab : a ≠ b) (aB : a B = B) (hC : a C = C ∧ b C = C) (bA : b A = A)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (hD : a D = D ∧ p D = D) (qC : q C = C) : D = C := by
  have e1 : q = a := eq_of_two hq ha hBC qB.1 qC aB hC.1
  have e2 : p = b :=
    perp_unique ha hp hb pA.2 (Perp.symm (e1 ▸ qB.2)) pA.1 bA
  by_contra hne
  exact hab (eq_of_two ha hb hne hD.1 hC.1 (e2 ▸ hD.2) hC.2)

/-- **The altitudes bisect the angles of the triangle of their feet** (§3.B;
Lučić, p. 129), in every absolute plane. Let no angle of the triangle `A B C`
be obtuse, and let `D`, `E`, `F` be the feet of its altitudes `p`, `q`, `r`.
Then the mirror `p` carries the leg `D E` of the angle at `D` onto the leg
`D F`: it is the bisector of that angle (`one_bisector`). -/
theorem feet_angle {A B C : X} (tri : Triangle A B C) {a b c p q r : X → X}
    (ha : IsMirror a) (hb : IsMirror b) (hc : IsMirror c) (hp : IsMirror p)
    (hq : IsMirror q) (hr : IsMirror r) (hA : b A = A ∧ c A = A)
    (hB : c B = B ∧ a B = B) (hC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (rC : r C = C ∧ Perp r c) (oA : NotObtuse B A C) (oB : NotObtuse C B A)
    (oC : NotObtuse A C B) {D E F : X} (hD : a D = D ∧ p D = D)
    (hE : b E = E ∧ q E = E) (hF : c F = F ∧ r F = F) (hDE : D ≠ E)
    (hDF : D ≠ F) : p D = D ∧ p '' ray D E = ray D F := by
  obtain ⟨hAB, hAC, hBC⟩ := tri_ne tri
  have aA : a A ≠ A := fun h => tri ⟨a, ha, h, hB.2, hC.1⟩
  have hab : a ≠ b := fun h => aA (h ▸ hA.1)
  have hac : a ≠ c := fun h => aA (h ▸ hA.2)
  have A0 : dist A A < dist A (a A) := by
    rw [dist_self]; exact dist_pos.mpr aA.symm
  -- the feet `E`, `F` lie on the side of `a` where `A` is
  have g1 := foot_between hAC.symm hb hq qB.2 hC.2 hA.1 qB.1 hE.1 hE.2 oC
    (oA.swap hAB hAC)
  have g2 := foot_between hAB.symm hc hr rC.2 hB.1 hA.2 rC.1 hF.1 hF.2
    (oB.swap hBC hAB.symm) oA
  have hCE : C ≠ E := fun e => hDE ((foot_vertex ha hb hp hq hBC hab hB.2 hC
    hA.1 pA qB hD (by rw [e]; exact hE.2)).trans e)
  have hBF : B ≠ F := fun e => hDF ((foot_vertex ha hc hp hr hBC.symm hac
    hC.1 hB.symm hA.2 pA rC hD (by rw [e]; exact hF.2)).trans e)
  have sE := same_side ha hC.1 aA (.inl g1) hCE A0
  have sF := same_side ha hB.2 aA (.inl g2) hBF A0
  have aF : a F ≠ F := fun e => by
    have : dist F (a A) = dist F A := by
      conv_lhs => rw [← e]
      exact ha.1.dist_eq _ _
    exact sF.ne this.symm
  -- both `S_p E` and `S_a E` lie on the line `D F`
  obtain ⟨l, hl, lD, lE⟩ := some_line D E
  obtain ⟨s, γ, hs, hγ, hr', h0, h1, hd, hray⟩ := ray_line hDF
  have sD : s D = D := by rw [← h0]; exact on_axis hr' 0
  have sF' : s F = F := by rw [← h1]; exact on_axis hr' _
  obtain ⟨k1, k2⟩ := feet_lines ha hb hc hp hq hr hA hB hC pA qB rC hD hE hF
    hDE hDF hl hs ⟨lD, lE⟩ ⟨sD, sF'⟩
  have k3 : s (p E) = p E := (k1 ▸ ⟨E, lE, rfl⟩ : p E ∈ axis s)
  have k4 : s (a E) = a E := (k2 ▸ ⟨E, lE, rfl⟩ : a E ∈ axis s)
  obtain ⟨t, ht⟩ := on_line hr' k3
  obtain ⟨u, hu⟩ := on_line hr' k4
  have hDt : ∀ t, dist D (γ t) = |t| := fun t => by
    rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  have t1 : |t| = dist D E := by
    rw [← hDt, ht]
    conv_lhs => rw [← hD.2]
    exact hp.1.dist_eq _ _
  have u1 : |u| = dist D E := by
    rw [← hDt, hu]
    conv_lhs => rw [← hD.1]
    exact ha.1.dist_eq _ _
  have d0 : 0 < dist D E := dist_pos.mpr hDE
  have hin : p E ∈ ray D F := by
    rw [hray]
    refine ⟨t, ?_, ht⟩
    by_contra! t0
    have hu0 : 0 ≤ u := by
      by_contra! u0
      -- then `S_p E = S_a E`, and the half-turn about `D` keeps `E`
      have e1 : t = u := by
        rw [abs_of_neg t0] at t1
        rw [abs_of_neg u0] at u1
        linarith
      have e2 : a (p E) = E := by
        rw [← ht, e1, hu, mirror_mirror ha]
      have e3 := (point_mirror hp ha pA.2 hD.2 hD.1 E).2
      rw [e2, dist_self, dist_comm] at e3
      linarith
    have h2 := same_side ha hD.1 aF ((hray _).mpr ⟨u, hu0, hu⟩) (fun e => by
      have := hDt u
      rw [hu, ← e, dist_self, u1] at this
      linarith) sF
    rw [ha.1.dist_eq] at h2
    have h3 : dist (a E) A = dist E (a A) := by
      conv_lhs => rw [← mirror_mirror ha A]
      exact ha.1.dist_eq _ _
    rw [h3] at h2
    exact lt_asymm h2 sE
  have hne : D ≠ p E := fun e => by
    have := hDt t
    rw [ht, ← e, dist_self, t1] at this
    linarith
  refine ⟨hD.2, ?_⟩
  have h2 := image_ray (equiv hp) D E
  change p '' ray D E = ray (p D) (p E) at h2
  rw [h2, hD.2, ray_eq hDF hin hne]

/-! ## Euclid's plane: what two mirrors do -/

/-- A mirror through `O` in the direction `e^{iα}`. -/
private lemma euclid_at {m : ℂ → ℂ} (hm : IsMirror m) {O : ℂ} {α : ℝ}
    (h : axis m = {z | ∃ t : ℝ, z = O + t * exp (α * I)}) (z : ℂ) :
    m z = O + exp (2 * α * I) * conj (z - O) := by
  obtain ⟨u, v, -, -, hz⟩ := euclid_mirror.mp hm
  obtain ⟨h1, h2⟩ := exp_facts α
  have on : ∀ t : ℝ, m (O + t * exp (α * I)) = O + t * exp (α * I) := fun t =>
    (h ▸ ⟨t, rfl⟩ : O + t * exp (α * I) ∈ axis m)
  have e0 := on 0
  have e1 := on 1
  rw [hz] at e0 e1
  simp only [ofReal_zero, ofReal_one, zero_mul, one_mul, add_zero, map_add]
    at e0 e1
  have hu : u = exp (α * I) ^ 2 := by
    linear_combination (-u) * h1 + exp (α * I) * (e1 - e0)
  rw [hz, h2, ← hu, map_sub]
  linear_combination e0

/-- **Two mirrors through a point make a turn** (§2, the Reference Point), in
Euclid's plane. The axes of the mirrors `m`, `n` pass through `O` in the
directions `e^{iα}` and `e^{iβ}`. Then the product, first `m`, then `n`, turns
the plane about `O` by the angle `2 (β - α)`. -/
theorem euclid_rotation {m n : ℂ → ℂ} (hm : IsMirror m) (hn : IsMirror n)
    {O : ℂ} {α β : ℝ}
    (hα : axis m = {z | ∃ t : ℝ, z = O + t * exp (α * I)})
    (hβ : axis n = {z | ∃ t : ℝ, z = O + t * exp (β * I)}) (z : ℂ) :
    n (m z) = O + exp ((2 * (β - α) : ℝ) * I) * (z - O) := by
  obtain ⟨h1, h2⟩ := exp_facts α
  rw [euclid_at hn hβ, euclid_at hm hα, add_sub_cancel_left, map_mul,
    conj_conj]
  have e : exp ((2 * (β - α) : ℝ) * I) =
      exp (2 * β * I) * conj (exp (2 * α * I)) := by
    rw [← exp_conj, ← exp_add]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
    push_cast
    ring
  rw [e]
  ring

/-- **Two mirrors with a common perpendicular make a shift** (§2, the
Reference Point), in Euclid's plane. If the axes of `m` and `n` are
perpendicular to the line `s` at `A` and at `B`, the product moves every point
by the vector `2 (B - A)`. -/
theorem euclid_translation {m n s : ℂ → ℂ} (hm : IsMirror m)
    (hn : IsMirror n) (hs : IsMirror s) (hms : Perp m s) (hns : Perp n s)
    {A B : ℂ} (hA : m A = A ∧ s A = A) (hB : n B = B ∧ s B = B) (z : ℂ) :
    n (m z) = z + 2 * (B - A) := by
  obtain ⟨u, v, hu, -, h⟩ := euclid_mirror.mp hs
  have key : ∀ {k : ℂ → ℂ} {C : ℂ}, IsMirror k → Perp k s →
      k C = C ∧ s C = C → ∀ z, k z = C - u * conj (z - C) := by
    intro k C hk hks ⟨kC, sC⟩ z
    obtain ⟨u', v', hu', -, h'⟩ := euclid_mirror.mp hk
    have e0 := congrFun hks.2 0
    have e1 := congrFun hks.2 1
    simp only [Function.comp_apply, h, h', map_add, map_mul, map_zero,
      map_one] at e0 e1
    have c1 := mul_conj_one hu
    have c2 := mul_conj_one hu'
    have e2 : u' ^ 2 = u ^ 2 := by
      linear_combination (u * u') * (e1 - e0) - u' ^ 2 * c1 + u ^ 2 * c2
    rw [h'] at kC ⊢
    rw [h] at sC
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with e | e <;> rw [e] at kC
    · refine absurd (funext fun w => ?_) hks.1
      rw [h, h', e]
      linear_combination kC - sC
    · rw [e, map_sub]
      linear_combination kC
  have mA := key hm hms hA
  have nB := key hn hns hB
  have sA := hA.2
  have sB := hB.2
  rw [h] at sA sB
  have c1 := mul_conj_one hu
  rw [mA, nB]
  simp only [map_sub, map_mul, conj_conj]
  linear_combination (z - A) * c1 + sB - sA

/-- In Euclid's plane lines in one direction have a common perpendicular. -/
private lemma euclid_perp_zero {k : ℂ → ℂ} {u w : ℂ} (hu : ‖u‖ = 1)
    (hw : u * conj w + w = 0) (h : ∀ z, k z = u * conj z + w) :
    Perp k (fun z => -u * conj z + 0) := by
  constructor
  · intro e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [h, map_zero, map_one] at e0 e1
    have : u = 0 := by linear_combination (1 / 2) * e1 - (1 / 2) * e0
    rw [this, norm_zero] at hu
    exact zero_ne_one hu
  · funext z
    simp only [Function.comp_apply, h, map_add, map_mul, map_neg, conj_conj,
      map_zero]
    linear_combination hw

/-- **A point or a perpendicular** (§3.A). In Euclid's plane two different
lines have either a common point or a common perpendicular, and never both:
there is no third kind of motion. -/
theorem euclid_point_or_perp {m n : ℂ → ℂ} (hm : IsMirror m)
    (hn : IsMirror n) (hmn : m ≠ n) :
    (∃ O, m O = O ∧ n O = O) ↔
      ¬ ∃ s, IsMirror s ∧ Perp m s ∧ Perp n s := by
  constructor
  · rintro ⟨O, hO⟩ ⟨s, hs, h1, h2⟩
    exact not_point_and_perp hm hn hs hmn h1 h2 O hO
  · intro h
    obtain ⟨u, v, hu, hv, h1⟩ := euclid_mirror.mp hm
    obtain ⟨u', v', hu', hv', h2⟩ := euclid_mirror.mp hn
    have c1 := mul_conj_one hu
    by_cases e : u = u'
    · subst e
      refine absurd ⟨_, euclid_mirror.mpr ⟨-u, 0, by rw [norm_neg, hu],
        by simp, fun _ => rfl⟩, euclid_perp_zero hu hv h1,
        euclid_perp_zero hu hv' h2⟩ h
    · have e' : 1 - u' * conj u ≠ 0 := fun h0 => e (by
        linear_combination (u * h0) + u' * c1)
      refine ⟨(u' * conj v + v') / (1 - u' * conj u),
        (common_point hm hn hmn _).mp ?_⟩
      rw [h2, h1, map_add, map_mul, conj_conj]
      field_simp
      ring

/-- **The pencils of Euclid's plane** (§3.A): the lines through a point and
the lines perpendicular to a line. Lines parallel to one line are the
perpendiculars of another. -/
theorem euclid_pencils {P : Set (ℂ → ℂ)} : IsPencil P ↔
    (∃ O, P = {m | IsMirror m ∧ m O = O}) ∨
      ∃ s, IsMirror s ∧ P = {m | IsMirror m ∧ Perp m s} := by
  constructor
  · intro hP
    obtain ⟨a, ha, b, hb, hab⟩ := two_lines hP
    have hA := hP.1 a ha
    have hB := hP.1 b hb
    have one : ∀ {Q : Set (ℂ → ℂ)}, IsPencil Q ∧ a ∈ Q ∧ b ∈ Q → P = Q :=
      fun h => (one_pencil hA hB hab).unique ⟨hP, ha, hb⟩ h
    by_cases h : ∃ O, a O = O ∧ b O = O
    · obtain ⟨O, h1, h2⟩ := h
      exact .inl ⟨O, one ⟨point_pencil O, ⟨hA, h1⟩, hB, h2⟩⟩
    · obtain ⟨s, hs, h1, h2⟩ := not_not.mp
        (mt (euclid_point_or_perp hA hB hab).mpr h)
      exact .inr ⟨s, hs, one ⟨perp_pencil hs, ⟨hA, h1⟩, hB, h2⟩⟩
  · rintro (⟨O, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact point_pencil O
    · exact perp_pencil hs

/-- **When do three mirrors make one mirror?** (§3.A) In Euclid's plane
exactly when the three lines have a common point or a common perpendicular. -/
theorem euclid_three_lines {a b c : ℂ → ℂ} (ha : IsMirror a)
    (hb : IsMirror b) (hc : IsMirror c) : IsMirror (c ∘ b ∘ a) ↔
      (∃ O, a O = O ∧ b O = O ∧ c O = O) ∨
      ∃ s, IsMirror s ∧ Perp a s ∧ Perp b s ∧ Perp c s := by
  rw [in_one_pencil ha hb hc]
  constructor
  · rintro ⟨P, hP, h1, h2, h3⟩
    rcases euclid_pencils.mp hP with ⟨O, rfl⟩ | ⟨s, hs, rfl⟩
    · exact .inl ⟨O, h1.2, h2.2, h3.2⟩
    · exact .inr ⟨s, hs, h1.2, h2.2, h3.2⟩
  · rintro (⟨O, h1, h2, h3⟩ | ⟨s, hs, h1, h2, h3⟩)
    · exact ⟨_, point_pencil O, ⟨ha, h1⟩, ⟨hb, h2⟩, hc, h3⟩
    · exact ⟨_, perp_pencil hs, ⟨ha, h1⟩, ⟨hb, h2⟩, hc, h3⟩

/-- In Euclid's plane two lines with one common perpendicular have all their
perpendiculars in common. -/
private lemma euclid_perps {m n s l : ℂ → ℂ} (hm : IsMirror m)
    (hn : IsMirror n) (hs : IsMirror s) (hl : IsMirror l) (h1 : Perp m s)
    (h2 : Perp n s) (h3 : Perp l m) : Perp l n := by
  obtain ⟨u, v, hu, hv, h⟩ := euclid_mirror.mp hs
  have c1 := mul_conj_one hu
  have key : ∀ {k r : ℂ → ℂ} {x y x' y' : ℂ}, ‖x‖ = 1 → ‖x'‖ = 1 →
      x * conj y + y = 0 → x' * conj y' + y' = 0 →
      (∀ z, k z = x * conj z + y) → (∀ z, r z = x' * conj z + y') →
      (Perp k r ↔ x' = -x) := by
    intro k r x y x' y' hx hx' hy hy' hk hr
    have c2 := mul_conj_one hx
    have c3 := mul_conj_one hx'
    constructor
    · intro hp
      have e0 := congrFun hp.2 0
      have e1 := congrFun hp.2 1
      simp only [Function.comp_apply, hk, hr, map_add, map_mul, map_zero,
        map_one] at e0 e1
      have e2 : x' ^ 2 = x ^ 2 := by
        linear_combination (-(x * x')) * (e1 - e0) - x' ^ 2 * c2 + x ^ 2 * c3
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp e2).resolve_left fun e => ?_
      obtain ⟨O, ⟨kO, rO⟩, -⟩ := perp_meet
        (euclid_mirror.mpr ⟨x, y, hx, hy, hk⟩)
        (euclid_mirror.mpr ⟨x', y', hx', hy', hr⟩) hp
      refine hp.1 (funext fun z => ?_)
      rw [hk] at kO ⊢
      rw [hr] at rO ⊢
      rw [e] at rO ⊢
      linear_combination kO - rO
    · rintro rfl
      refine ⟨fun e => ?_, funext fun z => ?_⟩
      · obtain ⟨e1, -⟩ := coeff fun z =>
          (hk z).symm.trans ((congrFun e z).trans (hr z))
        have : x = 0 := by linear_combination (1 / 2) * e1
        rw [this, norm_zero] at hx
        exact zero_ne_one hx
      · simp only [Function.comp_apply, hk, hr, map_add, map_mul, map_neg,
          conj_conj]
        linear_combination hy - hy'
  obtain ⟨u1, v1, hu1, hv1, e1⟩ := euclid_mirror.mp hm
  obtain ⟨u2, v2, hu2, hv2, e2⟩ := euclid_mirror.mp hn
  obtain ⟨u3, v3, hu3, hv3, e3⟩ := euclid_mirror.mp hl
  rw [key hu1 hu hv1 hv e1 h] at h1
  rw [key hu2 hu hv2 hv e2 h] at h2
  rw [key hu3 hu1 hv3 hv1 e3 e1] at h3
  rw [key hu3 hu2 hv3 hv2 e3 e2]
  linear_combination h3 - h1 + h2

/-- **Every triangle of Euclid's plane has a circumcircle** (§3.B): three
points that do not lie on one line are equally far from exactly one point. In
the hyperbolic plane this fails (`no_circle_example`). -/
theorem euclid_circumcentre {A B C : ℂ} (tri : Triangle A B C) :
    ∃! O, dist O A = dist O B ∧ dist O A = dist O C := by
  obtain ⟨hAB, hAC, hBC⟩ := tri_ne tri
  obtain ⟨⟨m, ⟨hm, mA⟩, -⟩, axm⟩ := bisector hAB
  obtain ⟨⟨n, ⟨hn, nA⟩, -⟩, axn⟩ := bisector hAC
  have hmn : m ≠ n := fun h => hBC (by rw [← mA, ← nA, h])
  have em : ∀ O, m O = O ↔ dist O A = dist O B := fun O =>
    Set.ext_iff.mp (axm m hm mA) O
  have en : ∀ O, n O = O ↔ dist O A = dist O C := fun O =>
    Set.ext_iff.mp (axn n hn nA) O
  obtain ⟨O, h1, h2⟩ : ∃ O, m O = O ∧ n O = O := by
    rw [euclid_point_or_perp hm hn hmn]
    rintro ⟨s, hs, p1, p2⟩
    -- the perpendicular `l` of `m` through `A` contains `B` and `C`
    obtain ⟨l, hl, pl, lA⟩ := (one_perp hm A).exists
    have pl' := euclid_perps hm hn hs hl p1 p2 pl
    refine tri ⟨l, hl, lA, ?_, ?_⟩
    · have := congrFun pl.2 A
      simp only [Function.comp_apply, lA, mA] at this
      exact this
    · have := congrFun pl'.2 A
      simp only [Function.comp_apply, lA, nA] at this
      exact this
  refine ⟨O, ⟨(em O).mp h1, (en O).mp h2⟩, fun Q ⟨h3, h4⟩ => ?_⟩
  by_contra hQ
  exact hmn (eq_of_two hm hn hQ ((em Q).mpr h3) h1 ((en Q).mpr h4) h2)

/-- **Every triangle of Euclid's plane has an orthocentre** (§3.B): its
altitudes `p`, `q`, `r` have exactly one common point. -/
theorem euclid_orthocentre {A B C : ℂ} (tri : Triangle A B C)
    {a b c p q r : ℂ → ℂ} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) (hp : IsMirror p) (hq : IsMirror q) (hr : IsMirror r)
    (hA : b A = A ∧ c A = A) (hB : c B = B ∧ a B = B) (hC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (rC : r C = C ∧ Perp r c) : ∃! H, p H = H ∧ q H = H ∧ r H = H := by
  by_cases h : ∃ H, p H = H ∧ q H = H
  · obtain ⟨H, pH, qH⟩ := h
    exact third_altitude tri ha hb hc hp hq hr hA hB hC pA qB rC pH qH
  · exfalso
    have hpq : p ≠ q := fun e => h ⟨A, pA.1, e ▸ pA.1⟩
    obtain ⟨s, hs, h1, h2⟩ := not_not.mp
      (mt (euclid_point_or_perp hp hq hpq).mpr h)
    -- `a` and `b` would be perpendicular to `q` at `C`
    have h3 : a = b := perp_unique hq ha hb
      (euclid_perps hp hq hs ha h1 h2 pA.2.symm) qB.2.symm hC.1 hC.2
    exact tri ⟨a, ha, h3 ▸ hA.1, hB.2, hC.1⟩

/-- **In Euclid's plane the third epicycle is a straight line** (§3.A and
§3.B). Parallel lines are the perpendiculars of one line `s`, and the images
of `A` in all of them make the line `t` through `A` parallel to `s`. -/
theorem euclid_epicycle_line {s : ℂ → ℂ} (hs : IsMirror s) (A : ℂ) :
    ∃ t, IsMirror t ∧ t A = A ∧
      (∀ m, IsMirror m → (Perp m t ↔ Perp m s)) ∧
      epicycle {m | IsMirror m ∧ Perp m s} A = axis t := by
  obtain ⟨n, hn, pn, nA⟩ := (one_perp hs A).exists
  obtain ⟨t, ht, pt, tA⟩ := (one_perp hn A).exists
  have key : ∀ m, IsMirror m → (Perp m t ↔ Perp m s) := fun m hm =>
    ⟨fun h => (euclid_perps hn hm ht hs pt.symm h pn.symm).symm,
      fun h => (euclid_perps hn hm hs ht pn h pt).symm⟩
  refine ⟨t, ht, tA, key, Set.ext fun Z => ⟨?_, fun hZ => ?_⟩⟩
  · rintro ⟨m, ⟨hm, h⟩, rfl⟩
    have := congrFun ((key m hm).mpr h).2 A
    simp only [Function.comp_apply, tA] at this
    exact this.symm
  · by_cases h : A = Z
    · exact ⟨n, ⟨hn, pn⟩, by rw [nA, h]⟩
    · obtain ⟨m, hm, hmA, -⟩ := facts.swap A Z h
      refine ⟨m, ⟨hm, (key m hm).mp ⟨fun e => h ?_, (comm_iff hm).mpr
        (eq_of_two (conj_mirror ht hm) ht h ?_ ?_ tA hZ)⟩⟩, hmA⟩
      · rw [← hmA, e, tA]
      · simp only [Function.comp_apply, hmA, show t Z = Z from hZ]
        rw [← hmA, mirror_mirror hm]
      · rw [← hmA]
        simp only [Function.comp_apply, mirror_mirror hm, tA]

/-! ### The worked examples -/

/-- The mirror in the line through `0` in the direction `e^{iα}` (§2). -/
noncomputable def turned (α : ℝ) (z : ℂ) : ℂ := exp (2 * α * I) * conj z

/-- The mirror in the vertical line `x = c` (§2). -/
def upright (c : ℝ) (z : ℂ) : ℂ := 2 * c - conj z

private lemma turned_three (α β γ : ℝ) :
    turned γ ∘ turned β ∘ turned α = turned (α - β + γ) := by
  funext z
  simp only [Function.comp_apply, turned, map_mul, conj_conj, ← exp_conj,
    conj_ofReal, conj_I, map_ofNat, map_neg]
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  push_cast
  ring

private lemma upright_three (a b c : ℝ) :
    upright c ∘ upright b ∘ upright a = upright (a - b + c) := by
  funext z
  simp only [Function.comp_apply, upright, map_sub, map_mul, conj_conj,
    conj_ofReal, map_ofNat]
  push_cast
  ring

/-- **The worked examples of §2 and §3.A.** Lines through one point at the
angles `α`, `β`, `γ` have the fourth line at `α - β + γ`, and the line at
`(α + γ) / 2` carries the first to the third and the second to the fourth:
`0°, 30°, 70°` give `40°`, with the axis at `35°`. The same holds for the
vertical lines `x = a, b, c`: `0, 1, 3` give `2`, with the axis `x = 1.5`. -/
theorem fourth_line_examples (a b c : ℝ) :
    (turned c ∘ turned b ∘ turned a = turned (a - b + c) ∧
      turned ((a + c) / 2) ∘ turned a ∘ turned ((a + c) / 2) = turned c ∧
      turned ((a + c) / 2) ∘ turned b ∘ turned ((a + c) / 2) =
        turned (a - b + c)) ∧
    upright c ∘ upright b ∘ upright a = upright (a - b + c) ∧
      upright ((a + c) / 2) ∘ upright a ∘ upright ((a + c) / 2) = upright c ∧
      upright ((a + c) / 2) ∘ upright b ∘ upright ((a + c) / 2) =
        upright (a - b + c) := by
  refine ⟨⟨turned_three _ _ _, ?_, ?_⟩, upright_three _ _ _, ?_, ?_⟩
  · rw [turned_three]; congr 1; ring
  · rw [turned_three]; congr 1; ring
  · rw [upright_three]; congr 1; ring
  · rw [upright_three]; congr 1; ring

/-- **The worked example of a glide reflection** (§2): the mirrors in `x = 0`,
`x = 1` and `y = 0` give `(x, y) ↦ (x + 2, -y)`, which keeps no point, and the
midpoint of `(x, y)` and its image is `(x + 1, 0)`. -/
theorem glide_example (z : ℂ) :
    (starRingEnd ℂ ∘ upright 1 ∘ upright 0) z = z.re + 2 - z.im * I ∧
    (starRingEnd ℂ ∘ upright 1 ∘ upright 0) z ≠ z ∧
    (z + (starRingEnd ℂ ∘ upright 1 ∘ upright 0) z) / 2 = z.re + 1 := by
  have h : (starRingEnd ℂ ∘ upright 1 ∘ upright 0) z =
      z.re + 2 - z.im * I := by
    apply Complex.ext <;> simp [upright]
    ring
  refine ⟨h, fun e => ?_, ?_⟩
  · rw [h] at e
    have := congrArg re e
    simp at this
  · rw [h]
    nth_rewrite 1 [← re_add_im z]
    ring

/-- **The worked example of §1**: the perpendicular bisectors of `AB` and `AC`
for `A = 0`, `B = 4`, `C = 2i` are `x = 2` and `y = 1`, and their common point
`2 + i` is at the distance `√5` from all three points. -/
theorem circumcentre_example :
    (∀ z : ℂ, (dist z 0 = dist z 4 ↔ z.re = 2) ∧
      (dist z 0 = dist z (2 * I) ↔ z.im = 1)) ∧
    dist (2 + I) 0 = √5 ∧ dist (2 + I) 4 = √5 ∧
      dist (2 + I) (2 * I) = √5 := by
  have key : ∀ z w : ℂ, dist z w = √((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) :=
    dist_eq_re_im
  refine ⟨fun z => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [key, key, Real.sqrt_inj (by positivity) (by positivity)]
    simp
    constructor <;> intro h <;> nlinarith
  · rw [key, key, Real.sqrt_inj (by positivity) (by positivity)]
    simp
    constructor <;> intro h <;> nlinarith
  · rw [key]; norm_num
  · rw [key]; norm_num
  · rw [key]; norm_num

/-! ## The hyperbolic plane: the turn about a point -/

/-- **The disc coordinate at the point `O`** of the hyperbolic plane (§2): the
map `z ↦ (z - O) / (z - conj O)` carries the half-plane to the unit disc and
`O` to its centre, and the lines through `O` to the diameters. -/
noncomputable def polar (O z : ℍ) : ℂ := ((z : ℂ) - O) / (z - conj (O : ℂ))

private lemma polar_den (O z : ℍ) : (z : ℂ) - conj (O : ℂ) ≠ 0 := by
  intro h
  have := congrArg im h
  simp at this
  linarith [z.im_pos, O.im_pos]

private lemma polar_self (O : ℍ) : polar O O = 0 := by simp [polar]

/-- **The distance in the disc** (§2): `z` lies at the distance
`tanh (dist z O / 2)` from the centre. -/
theorem polar_norm (O z : ℍ) : ‖polar O z‖ = Real.tanh (dist z O / 2) := by
  rw [UpperHalfPlane.tanh_half_dist, polar, norm_div, dist_eq_norm,
    dist_eq_norm]

private lemma polar_inj {O z w : ℍ} (h : polar O z = polar O w) : z = w := by
  rw [polar, polar, div_eq_div_iff (polar_den O z) (polar_den O w)] at h
  have h0 : (O : ℂ) - conj (O : ℂ) ≠ 0 := polar_den O O
  refine UpperHalfPlane.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right h0))
  linear_combination h

private lemma gl_den {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1) (z : ℍ) :
    (a 2 : ℂ) * conj (z : ℂ) - a 0 ≠ 0 := by
  intro h0
  have h1 := congrArg im h0
  have h2 := congrArg re h0
  simp at h1 h2
  rcases h1 with h1 | h1
  · rw [h1] at h h2
    have h3 : a 0 = 0 := by linarith
    rw [h3] at h
    norm_num at h
  · exact z.im_ne_zero h1

/-- A mirror through `O` in the disc. -/
private lemma polar_gl {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1) {O : ℍ}
    (hO : gl a h • O = O) (z : ℍ) : polar O (gl a h • z) =
      (a 2 * O - a 0) / (a 2 * conj (O : ℂ) - a 0) * conj (polar O z) := by
  have hz := (gl_smul h z _).mp rfl
  have e1 := (gl_smul h O O).mp hO
  have e2 := congrArg (starRingEnd ℂ) e1
  simp only [map_add, map_sub, map_mul, conj_conj, conj_ofReal] at e2
  have hD := gl_den h z
  set w : ℂ := ((gl a h • z : ℍ) : ℂ) with hw
  have h1 : (w - O) * (a 2 * conj (z : ℂ) - a 0) =
      -(a 2 * O - a 0) * (conj (z : ℂ) - conj (O : ℂ)) := by
    linear_combination -hz + e2
  have h2 : (w - conj (O : ℂ)) * (a 2 * conj (z : ℂ) - a 0) =
      -(a 2 * conj (O : ℂ) - a 0) * (conj (z : ℂ) - O) := by
    linear_combination -hz + e1
  have d1 := gl_den h O
  have d2 : conj (z : ℂ) - O ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr (polar_den O z)
    simpa using this
  rw [polar, polar, ← hw, ← mul_div_mul_right _ _ hD, h1, h2, map_div₀,
    map_sub, map_sub, conj_conj]
  field_simp

/-- **The mirrors through a point** (§2). In the disc coordinate at `O` the
mirrors that keep `O` are exactly the maps `w ↦ e^{2iα} conj w`, as in
Euclid's plane. -/
theorem polar_mirror_iff {m : ℍ → ℍ} {O : ℍ} : IsMirror m ∧ m O = O ↔
    ∃ α : ℝ, ∀ z, polar O (m z) = exp (2 * α * I) * conj (polar O z) := by
  constructor
  · rintro ⟨hm, mO⟩
    obtain ⟨a, h, rfl⟩ := normal_exists hm
    set u : ℂ := (a 2 * O - a 0) / (a 2 * conj (O : ℂ) - a 0) with hu
    have hu1 : ‖u‖ = 1 := by
      have : (a 2 : ℂ) * O - a 0 = conj ((a 2 : ℂ) * conj (O : ℂ) - a 0) := by
        simp
      rw [hu, this, norm_div, norm_conj, div_self
        (norm_ne_zero_iff.mpr (gl_den h O))]
    refine ⟨u.arg / 2, fun z => ?_⟩
    have e : exp (2 * ((u.arg / 2 : ℝ) : ℂ) * I) = u := by
      have := norm_mul_exp_arg_mul_I u
      rw [hu1, ofReal_one, one_mul] at this
      rw [show 2 * ((u.arg / 2 : ℝ) : ℂ) * I = u.arg * I by push_cast; ring,
        this]
    rw [e]
    exact polar_gl h mO z
  · rintro ⟨α, hα⟩
    -- the mirror with this angle
    have hy := O.im_ne_zero
    set s := Real.sin α / O.im with hs
    set r := s * O.re - Real.cos α with hr
    obtain ⟨q, hq⟩ : ∃ q, q = s * (O.re ^ 2 + O.im ^ 2) - 2 * r * O.re :=
      ⟨_, rfl⟩
    have hu : (![r, q, s] : Fin 3 → ℝ) 0 ^ 2 +
        (![r, q, s] : Fin 3 → ℝ) 1 * (![r, q, s] : Fin 3 → ℝ) 2 = 1 := by
      simp only [Matrix.cons_val]
      rw [hq]
      have h1 : s * O.im = Real.sin α := by rw [hs]; field_simp
      have h2 : s * O.re - r = Real.cos α := by rw [hr]; ring
      have := Real.sin_sq_add_cos_sq α
      rw [← h1, ← h2] at this
      linear_combination this
    have hO : gl _ hu • O = O := by
      rw [gl_fixed]
      simp only [Matrix.cons_val]
      rw [hq]
      ring
    have hc : ((![r, q, s] : Fin 3 → ℝ) 2 : ℂ) * O -
        (![r, q, s] : Fin 3 → ℝ) 0 = exp (α * I) := by
      simp only [Matrix.cons_val]
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      have h1 : s * O.im = Real.sin α := by rw [hs]; field_simp
      apply Complex.ext
      · simp [hr, cos_ofReal_re]
      · simp [h1, sin_ofReal_re]
    have : m = fun z => gl _ hu • z := by
      funext z
      refine polar_inj (O := O) ?_
      have hc' := congrArg (starRingEnd ℂ) hc
      simp only [map_sub, map_mul, conj_ofReal] at hc'
      rw [hα, polar_gl hu hO, hc, hc']
      congr 1
      rw [eq_div_iff ((map_ne_zero _).mpr (exp_ne_zero _)), ← exp_conj,
        ← exp_add]
      congr 1
      simp only [map_mul, conj_ofReal, conj_I]
      ring
    subst this
    exact ⟨normal_mirror ⟨hu, rfl⟩, hO⟩

/-- A mirror through `O` whose axis is the diameter in the direction `e^{iα}`.
-/
private lemma polar_at {m : ℍ → ℍ} (hm : IsMirror m) {O : ℍ} {α : ℝ}
    (h : axis m = {z | ∃ t : ℝ, polar O z = t * exp (α * I)}) (z : ℍ) :
    polar O (m z) = exp (2 * α * I) * conj (polar O z) := by
  have on : ∀ z, m z = z ↔ ∃ t : ℝ, polar O z = t * exp (α * I) := fun z => by
    change z ∈ axis m ↔ _
    rw [h]; rfl
  have mO : m O = O := (on O).mpr ⟨0, by rw [polar_self]; simp⟩
  obtain ⟨β, hβ⟩ := polar_mirror_iff.mp ⟨hm, mO⟩
  obtain ⟨p, hp, hpO⟩ : ∃ p, m p = p ∧ p ≠ O := by
    obtain ⟨-, -, p, q, hpq, hp, hq⟩ := id hm
    by_cases hpO : p = O
    · exact ⟨q, hq, fun h => hpq (hpO.trans h.symm)⟩
    · exact ⟨p, hp, hpO⟩
  obtain ⟨t, ht⟩ := (on p).mp hp
  have t0 : (t : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, ← polar_self O] at ht
    exact hpO (polar_inj ht)
  obtain ⟨h1, h2⟩ := exp_facts α
  have h3 := hβ p
  rw [hp, ht, map_mul, conj_ofReal] at h3
  have h4 : exp (α * I) = exp (2 * β * I) * conj (exp (α * I)) :=
    mul_left_cancel₀ t0 (by linear_combination h3)
  rw [hβ, h2]
  congr 1
  linear_combination (-exp (2 * β * I)) * h1 - exp (α * I) * h4

/-- **The axis of a mirror through `O`** is, in the disc coordinate at `O`,
the diameter in the direction `e^{iα}` (§2). -/
theorem polar_axis {m : ℍ → ℍ} {O : ℍ} {α : ℝ}
    (h : ∀ z, polar O (m z) = exp (2 * α * I) * conj (polar O z)) :
    axis m = {z | ∃ t : ℝ, polar O z = t * exp (α * I)} := by
  obtain ⟨h1, h2⟩ := exp_facts α
  ext z
  change m z = z ↔ _
  have : m z = z ↔ polar O (m z) = polar O z := ⟨congrArg _, polar_inj⟩
  rw [this, h, h2]
  constructor
  · intro hz
    have hr : conj (polar O z * conj (exp (α * I))) =
        polar O z * conj (exp (α * I)) := by
      rw [map_mul, conj_conj]
      linear_combination conj (exp (α * I)) * hz -
        (exp (α * I) * conj (polar O z)) * h1
    obtain ⟨t, ht⟩ := conj_eq_iff_real.mp hr
    refine ⟨t, ?_⟩
    rw [← ht]
    linear_combination (-(polar O z)) * h1
  · rintro ⟨t, ht⟩
    rw [ht, map_mul, conj_ofReal]
    linear_combination (t * exp (α * I)) * h1

/-- **Two mirrors through a point make a turn** (§2, the Reference Point), in
the hyperbolic plane. In the disc coordinate at `O` the axes of the mirrors
`m`, `n` are the diameters in the directions `e^{iα}` and `e^{iβ}`. Then the
product, first `m`, then `n`, turns the disc by the angle `2 (β - α)`. -/
theorem half_rotation {m n : ℍ → ℍ} (hm : IsMirror m) (hn : IsMirror n)
    {O : ℍ} {α β : ℝ}
    (hα : axis m = {z | ∃ t : ℝ, polar O z = t * exp (α * I)})
    (hβ : axis n = {z | ∃ t : ℝ, polar O z = t * exp (β * I)}) (z : ℍ) :
    polar O (n (m z)) = exp ((2 * (β - α) : ℝ) * I) * polar O z := by
  rw [polar_at hn hβ, polar_at hm hα, map_mul, conj_conj]
  have e : exp ((2 * (β - α) : ℝ) * I) =
      exp (2 * β * I) * conj (exp (2 * α * I)) := by
    rw [← exp_conj, ← exp_add]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
    push_cast
    ring
  rw [e]
  ring

/-- The point of the disc as a vector of the length `sinh (dist z O)`. -/
private noncomputable def lift (O z : ℍ) : ℂ :=
  ⟨((z.re - O.re) ^ 2 + z.im ^ 2 - O.im ^ 2) / (2 * z.im * O.im),
    -(2 * O.im * (z.re - O.re)) / (2 * z.im * O.im)⟩

private lemma lift_norm (O z : ℍ) : ‖lift O z‖ = Real.sinh (dist z O) := by
  have hz := z.im_pos
  have hO := O.im_pos
  have h1 := Real.cosh_sq (dist z O)
  rw [UpperHalfPlane.cosh_dist'] at h1
  have h2 : ‖lift O z‖ ^ 2 = Real.sinh (dist z O) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, lift]
    have h3 : Real.sinh (dist z O) ^ 2 =
        (((z.re - O.re) ^ 2 + z.im ^ 2 + O.im ^ 2) /
          (2 * z.im * O.im)) ^ 2 - 1 := by linarith
    rw [h3]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr dist_nonneg)).mp
    h2

private lemma lift_polar (O z : ℍ) :
    ∃ r : ℝ, 0 < r ∧ polar O z = r • lift O z := by
  have hz := z.im_pos
  have hO := O.im_pos
  have hA : 0 < (z.re - O.re) ^ 2 + (z.im + O.im) ^ 2 := by positivity
  refine ⟨2 * z.im * O.im / ((z.re - O.re) ^ 2 + (z.im + O.im) ^ 2),
    by positivity, ?_⟩
  have hn : normSq ((z : ℂ) - conj (O : ℂ)) =
      (z.re - O.re) ^ 2 + (z.im + O.im) ^ 2 := by
    rw [normSq_apply]; simp; ring
  rw [polar, lift]
  apply Complex.ext
  · rw [div_re, hn, smul_re]
    simp
    field_simp
    ring
  · rw [div_im, hn, smul_im]
    simp
    field_simp
    ring

/-- **The angle at `O` by distances** (§2): the law of cosines of the
hyperbolic plane holds with the angle that is seen at the centre of the disc.
So the turn of the disc is the turn of the plane. -/
theorem polar_cosines (O z w : ℍ) : Real.cosh (dist z w) =
    Real.cosh (dist z O) * Real.cosh (dist w O) -
      Real.sinh (dist z O) * Real.sinh (dist w O) *
        Real.cos (InnerProductGeometry.angle (polar O z) (polar O w)) := by
  obtain ⟨r, r0, hr⟩ := lift_polar O z
  obtain ⟨s, s0, hs⟩ := lift_polar O w
  rw [hr, hs, InnerProductGeometry.angle_smul_left_of_pos _ _ r0,
    InnerProductGeometry.angle_smul_right_of_pos _ _ s0,
    ← lift_norm, ← lift_norm]
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (lift O z)
    (lift O w)
  rw [mul_comm] at h
  rw [h, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist',
    UpperHalfPlane.cosh_dist', Complex.inner, lift, lift]
  have hz := z.im_pos
  have hw := w.im_pos
  have hO := O.im_pos
  simp
  field_simp
  ring

/-! ## The hyperbolic plane: the edge and the third motion -/

/-- **The edge** `ℝ ∪ {∞}` of the half-plane (§2) is moved by the same matrix
as the plane: `edge f` is the set of its points that the isometry `f` keeps.
For a mirror these are the two ends of its line (`half_axis`). -/
def edge (f : ℍ → ℍ) : Set (OnePoint ℝ) :=
  {Ω | ∃ g : GL (Fin 2) ℝ, (∀ z, f z = g • z) ∧ g • Ω = Ω}

/-- Matrices with the same action on the plane have it on the edge. -/
private lemma same_edge {g h : GL (Fin 2) ℝ} (e : ∀ z : ℍ, g • z = h • z)
    (Ω : OnePoint ℝ) : g • Ω = h • Ω := by
  have h1 : h⁻¹ * g ∈ Subgroup.center (GL (Fin 2) ℝ) :=
    UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mp fun z => by
      rw [mul_smul, e, inv_smul_smul]
  obtain ⟨a, ha⟩ :=
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp h1
  set k := h⁻¹ * g with hk
  have e00 : k 0 0 = a := by
    rw [← ha]; simp
  have e01 : k 0 1 = 0 := by
    rw [← ha]; simp
  have e10 : k 1 0 = 0 := by
    rw [← ha]; simp
  have e11 : k 1 1 = a := by
    rw [← ha]; simp
  have a0 : a ≠ 0 := by
    rintro rfl
    refine k.det_ne_zero ?_
    rw [← ha]; simp
  have h2 : k • Ω = Ω := by
    induction Ω using OnePoint.rec with
    | infty => exact OnePoint.smul_infty_eq_self_iff.mpr e10
    | coe x =>
      rw [OnePoint.smul_some_eq_ite, e00, e01, e10, e11, zero_mul, zero_add,
        ite_eq_right a0, add_zero, mul_div_cancel_left₀ x a0]
  rw [hk, mul_smul, inv_smul_eq_iff] at h2
  exact h2

/-- **The matrix does not matter** (§2): any matrix that moves the plane as
`f` does tells which points of the edge `f` keeps. -/
theorem edge_iff {f : ℍ → ℍ} {g : GL (Fin 2) ℝ} (h : ∀ z, f z = g • z)
    (Ω : OnePoint ℝ) : Ω ∈ edge f ↔ g • Ω = Ω := by
  constructor
  · rintro ⟨k, hk, hΩ⟩
    rw [same_edge (h := k) fun z => (h z).symm.trans (hk z), hΩ]
  · exact fun hΩ => ⟨g, h, hΩ⟩

/-- The ends of a mirror from its normal. -/
private lemma edge_infty {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1) :
    OnePoint.infty ∈ edge (fun z => gl a h • z) ↔ a 2 = 0 := by
  rw [edge_iff fun _ => rfl, OnePoint.smul_infty_eq_self_iff]
  rfl

private lemma edge_real {a : Fin 3 → ℝ} (h : a 0 ^ 2 + a 1 * a 2 = 1)
    (x : ℝ) : (x : OnePoint ℝ) ∈ edge (fun z => gl a h • z) ↔
      a 2 * x ^ 2 - 2 * a 0 * x - a 1 = 0 := by
  rw [edge_iff fun _ => rfl,
    ← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
  have e : (gl a h).fixpointPolynomial.aeval x =
      a 2 * x ^ 2 - 2 * a 0 * x - a 1 := by
    have e1 : (gl a h) 0 0 = a 0 := rfl
    have e2 : (gl a h) 0 1 = a 1 := rfl
    have e3 : (gl a h) 1 0 = a 2 := rfl
    have e4 : (gl a h) 1 1 = -a 0 := rfl
    simp [Matrix.GeneralLinearGroup.fixpointPolynomial, e1, e2, e3, e4]
    ring
  rw [e]

/-- **The lines of the half-plane** (§3.A). The axis of a mirror is a vertical
half-line `Re z = c`, with the ends `c` and `∞`, or a half-circle of radius
`r` about a real point `c`, with the ends `c - r` and `c + r`. -/
theorem half_axis {m : ℍ → ℍ} (hm : IsMirror m) :
    (∃ c : ℝ, axis m = {z | z.re = c} ∧
      edge m = {(c : OnePoint ℝ), OnePoint.infty}) ∨
    ∃ c r : ℝ, 0 < r ∧ axis m = {z | (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2} ∧
      edge m = {((c - r : ℝ) : OnePoint ℝ), ((c + r : ℝ) : OnePoint ℝ)} := by
  obtain ⟨a, h, rfl⟩ := normal_exists hm
  by_cases a2 : a 2 = 0
  · left
    have a0 : a 0 ≠ 0 := fun h0 => by rw [a2, h0] at h; norm_num at h
    refine ⟨-a 1 / (2 * a 0), ?_, ?_⟩
    · ext z
      change gl a h • z = z ↔ z.re = _
      rw [gl_fixed, a2, eq_div_iff (mul_ne_zero two_ne_zero a0)]
      constructor <;> intro h1 <;> linarith
    · ext Ω
      induction Ω using OnePoint.rec with
      | infty => simp [edge_infty, a2]
      | coe x =>
        rw [edge_real, a2]
        simp only [Set.mem_insert_iff, OnePoint.coe_eq_coe,
          Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false]
        rw [eq_div_iff (mul_ne_zero two_ne_zero a0)]
        constructor <;> intro h1 <;> linarith
  · right
    have hr : |a 2|⁻¹ ^ 2 = (a 2 ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
    refine ⟨a 0 / a 2, |a 2|⁻¹, inv_pos.mpr (abs_pos.mpr a2), ?_, ?_⟩
    · ext z
      change gl a h • z = z ↔ _ = _
      rw [gl_fixed, hr]
      constructor
      · intro h1
        field_simp
        linear_combination a 2 * h1 + h
      · intro h1
        field_simp at h1
        refine mul_left_cancel₀ a2 ?_
        linear_combination h1 - h
    · ext Ω
      induction Ω using OnePoint.rec with
      | infty => simp [edge_infty, a2]
      | coe x =>
        rw [edge_real]
        simp only [Set.mem_insert_iff, OnePoint.coe_eq_coe,
          Set.mem_singleton_iff]
        have e : a 2 * x ^ 2 - 2 * a 0 * x - a 1 = 0 ↔
            (x - a 0 / a 2) ^ 2 = |a 2|⁻¹ ^ 2 := by
          rw [hr]
          constructor
          · intro h1
            field_simp
            linear_combination a 2 * h1 + h
          · intro h1
            field_simp at h1
            refine mul_left_cancel₀ a2 ?_
            linear_combination h1 - h
        rw [e, sq_eq_sq_iff_eq_or_eq_neg]
        constructor
        · rintro (h1 | h1)
          · exact .inr (by linarith)
          · exact .inl (by linarith)
        · rintro (h1 | h1)
          · exact .inr (by linarith)
          · exact .inl (by linarith)

/-- A line has two ends. -/
private lemma two_ends {m : ℍ → ℍ} (hm : IsMirror m) :
    ∃ p q : OnePoint ℝ, p ≠ q ∧ edge m = {p, q} := by
  rcases half_axis hm with ⟨c, -, h⟩ | ⟨c, r, hr, -, h⟩
  · exact ⟨_, _, OnePoint.coe_ne_infty c, h⟩
  · refine ⟨_, _, fun e => ?_, h⟩
    have := OnePoint.coe_injective e
    linarith

/-- Two ends of a line are all its ends. -/
private lemma edge_pair {m : ℍ → ℍ} (hm : IsMirror m) {p q : OnePoint ℝ}
    (hpq : p ≠ q) (h1 : p ∈ edge m) (h2 : q ∈ edge m) : edge m = {p, q} := by
  obtain ⟨p', q', -, h3⟩ := two_ends hm
  rw [h3] at h1 h2 ⊢
  rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
  · exact absurd h2.symm hpq
  · rw [Set.mem_singleton_iff.mp h2]
  · rw [h2, Set.mem_singleton_iff.mp h1, Set.pair_comm]
  · exact absurd ((Set.mem_singleton_iff.mp h1).trans
      (Set.mem_singleton_iff.mp h2).symm) hpq

/-- **One line with two given ends** (§3.A): two different points of the edge
are the ends of exactly one line. -/
theorem one_line_ends {p q : OnePoint ℝ} (hpq : p ≠ q) :
    ∃! m, IsMirror m ∧ edge m = {p, q} := by
  -- the mirrors that keep both points: one exists, and there is no other
  have key : ∃ m, IsMirror m ∧ (p ∈ edge m ∧ q ∈ edge m) ∧
      ∀ n, IsMirror n → p ∈ edge n → q ∈ edge n → n = m := by
    have up : ∀ x : ℝ, ∃ m, IsMirror m ∧
        ((x : OnePoint ℝ) ∈ edge m ∧ OnePoint.infty ∈ edge m) ∧
        ∀ n, IsMirror n → (x : OnePoint ℝ) ∈ edge n →
          OnePoint.infty ∈ edge n → n = m := by
      intro x
      have hu : (![1, -2 * x, 0] : Fin 3 → ℝ) 0 ^ 2 +
          (![1, -2 * x, 0] : Fin 3 → ℝ) 1 *
            (![1, -2 * x, 0] : Fin 3 → ℝ) 2 = 1 := by
        simp
      refine ⟨_, normal_mirror ⟨hu, rfl⟩, ⟨(edge_real hu x).mpr (by simp),
        (edge_infty hu).mpr (by simp)⟩, fun n hn h1 h2 => ?_⟩
      obtain ⟨b, hb, rfl⟩ := normal_exists hn
      rw [edge_infty] at h2
      rw [edge_real, h2] at h1
      rw [halfNormals.eq_iff (a := b) (b := ![1, -2 * x, 0]) ⟨hb, rfl⟩
        ⟨hu, rfl⟩]
      have h3 : b 0 * b 0 = 1 := by rw [h2] at hb; linarith
      rcases mul_self_eq_one_iff.mp h3 with h4 | h4
      · left; ext i
        fin_cases i
        · simp [h4]
        · simp; rw [h4] at h1; linarith
        · simp [h2]
      · right; ext i
        fin_cases i
        · simp [h4]
        · simp; rw [h4] at h1; linarith
        · simp [h2]
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hpq
      | coe y =>
        obtain ⟨m, hm, h1, h2⟩ := up y
        exact ⟨m, hm, h1.symm, fun n hn h3 h4 => h2 n hn h4 h3⟩
    | coe x =>
      induction q using OnePoint.rec with
      | infty => exact up x
      | coe y =>
        have hxy : x - y ≠ 0 := fun h => hpq (by rw [sub_eq_zero.mp h])
        have hu : (![(x + y) / (x - y), -(2 * x * y) / (x - y), 2 / (x - y)]
            : Fin 3 → ℝ) 0 ^ 2 +
            (![(x + y) / (x - y), -(2 * x * y) / (x - y), 2 / (x - y)]
              : Fin 3 → ℝ) 1 *
            (![(x + y) / (x - y), -(2 * x * y) / (x - y), 2 / (x - y)]
              : Fin 3 → ℝ) 2 = 1 := by
          simp only [Matrix.cons_val]
          field_simp
          ring
        refine ⟨_, normal_mirror ⟨hu, rfl⟩, ⟨(edge_real hu x).mpr ?_,
          (edge_real hu y).mpr ?_⟩, fun n hn h1 h2 => ?_⟩
        · simp only [Matrix.cons_val]; field_simp; ring
        · simp only [Matrix.cons_val]; field_simp; ring
        · obtain ⟨b, hb, rfl⟩ := normal_exists hn
          rw [edge_real] at h1 h2
          rw [halfNormals.eq_iff (a := b)
            (b := ![(x + y) / (x - y), -(2 * x * y) / (x - y), 2 / (x - y)])
            ⟨hb, rfl⟩ ⟨hu, rfl⟩]
          have h3 : 2 * b 0 = b 2 * (x + y) :=
            mul_left_cancel₀ hxy (by linear_combination h2 - h1)
          have h4 : b 1 = -(b 2 * x * y) := by linear_combination -h1 - x * h3
          have h5 : (b 2 * (x - y) / 2) * (b 2 * (x - y) / 2) = 1 := by
            have : b 0 = b 2 * (x + y) / 2 := by linarith
            rw [this, h4] at hb
            linear_combination hb
          rcases mul_self_eq_one_iff.mp h5 with h6 | h6
          · left; ext i
            have h7 : b 2 = 2 / (x - y) := by
              rw [eq_div_iff hxy]; linarith
            fin_cases i
            · simp; rw [show b 0 = b 2 * (x + y) / 2 by linarith, h7]; ring
            · simp; rw [h4, h7]; ring
            · simp [h7]
          · right; ext i
            have h7 : b 2 = -(2 / (x - y)) := by
              rw [← neg_div, eq_div_iff hxy]; linarith
            fin_cases i
            · simp; rw [show b 0 = b 2 * (x + y) / 2 by linarith, h7]; ring
            · simp; rw [h4, h7]; ring
            · simp [h7]
  obtain ⟨m, hm, ⟨h1, h2⟩, huniq⟩ := key
  exact ⟨m, ⟨hm, edge_pair hm hpq h1 h2⟩, fun n hn =>
    huniq n hn.1 (by rw [hn.2]; simp) (by rw [hn.2]; simp)⟩

/-! ### Two lines and their motion -/

/-- What two different mirrors of the half-plane have in common, and what
their product keeps. -/
private lemma half_types {m n : ℍ → ℍ} (hm : IsMirror m) (hn : IsMirror n)
    (hmn : m ≠ n) :
    ((∃ O, m O = O ∧ n O = O) ∧ edge (n ∘ m) = ∅) ∨
    ((∃ Ω, Ω ∈ edge m ∧ Ω ∈ edge n ∧ edge (n ∘ m) = {Ω}) ∧
      ∀ z, n (m z) ≠ z) ∨
    ((∃ s, IsMirror s ∧ Perp m s ∧ Perp n s ∧ edge (n ∘ m) = edge s) ∧
      (∀ z, n (m z) ≠ z) ∧ ∀ Ω ∈ edge (n ∘ m), Ω ∉ edge m) := by
  obtain ⟨a, ha, rfl⟩ := normal_exists hm
  obtain ⟨b, hb, rfl⟩ := normal_exists hn
  set M := gl a ha
  set N := gl b hb
  have hf : ∀ z : ℍ, ((fun z : ℍ => N • z) ∘ fun z => M • z) z =
      (N * M) • z := fun z => (mul_smul N M z).symm
  -- on the edge a mirror undoes itself too
  have hMM : ∀ Ω : OnePoint ℝ, M • M • Ω = Ω := fun Ω => by
    have := same_edge (g := M * M) (h := 1) (fun z => by
      rw [mul_smul, one_smul]; exact mirror_mirror hm z) Ω
    rwa [mul_smul, one_smul] at this
  have hNN : ∀ Ω : OnePoint ℝ, N • N • Ω = Ω := fun Ω => by
    have := same_edge (g := N * N) (h := 1) (fun z => by
      rw [mul_smul, one_smul]; exact mirror_mirror hn z) Ω
    rwa [mul_smul, one_smul] at this
  have hd : (N * M).val.det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, gl_val, gl_val, mat_det, mat_det, ha,
      hb]
    norm_num
  have hne : ∀ g : GL (Fin 2) ℝ, (∀ z : ℍ, g • z = z) → N * M ≠ g := by
    intro g hg h
    obtain ⟨z, hz⟩ := comp_ne_id hn hmn
    exact hz (by rw [hf, h, hg])
  have h1 := hne 1 fun z => one_smul _ z
  have h2 := hne (-1) fun z => by rw [UpperHalfPlane.neg_smul, one_smul]
  have hedge : ∀ Ω, Ω ∈ edge ((fun z : ℍ => N • z) ∘ fun z => M • z) ↔
      N • M • Ω = Ω := fun Ω => by rw [edge_iff hf, mul_smul]
  have hM : ∀ Ω, Ω ∈ edge (fun z : ℍ => M • z) ↔ M • Ω = Ω :=
    edge_iff fun _ => rfl
  have hN : ∀ Ω, Ω ∈ edge (fun z : ℍ => N • z) ↔ N • Ω = Ω :=
    edge_iff fun _ => rfl
  -- a kept point `Ω` of the edge has one image in both mirrors, kept as well
  have same : ∀ Ω : OnePoint ℝ, N • M • Ω = Ω → N • Ω = M • Ω := fun Ω h => by
    rw [← hNN (M • Ω), h]
  have image : ∀ Ω : OnePoint ℝ, N • M • Ω = Ω → N • M • M • Ω = M • Ω :=
    fun Ω h => by rw [hMM, same Ω h]
  rcases IntroAffine.half_plane_types hd h1 h2 with
    ⟨-, ⟨O, hO, -⟩, h⟩ | ⟨-, h, Ω, hΩ, huniq⟩ | ⟨-, h, p, q, hpq, hfix⟩
  · refine .inl ⟨⟨O, (common_point hm hn hmn O).mp ((hf O).trans hO)⟩, ?_⟩
    ext Ω
    rw [hedge, ← mul_smul]
    simpa using h Ω
  · simp only [mul_smul] at hΩ huniq
    have hMΩ : M • Ω = Ω := huniq _ (image Ω hΩ)
    refine .inr (.inl ⟨⟨Ω, (hM Ω).mpr hMΩ, (hN Ω).mpr
      ((same Ω hΩ).trans hMΩ), ?_⟩, fun z hz => h z ((hf z).symm.trans hz)⟩)
    ext c
    rw [hedge]
    exact ⟨huniq c, fun hc => by rw [Set.mem_singleton_iff.mp hc]; exact hΩ⟩
  · simp only [mul_smul] at hfix
    have hp := (hfix p).mpr (.inl rfl)
    have hq := (hfix q).mpr (.inr rfl)
    -- each of the two mirrors exchanges `p` and `q`
    have hMp : M • p = q := by
      refine ((hfix _).mp (image p hp)).resolve_left fun e1 => ?_
      have e2 : M • q = q := by
        refine ((hfix _).mp (image q hq)).resolve_left fun e2 => hpq ?_
        rw [← hMM p, e1, ← e2, hMM]
      exact hmn ((one_line_ends hpq).unique
        ⟨hm, edge_pair hm hpq ((hM p).mpr e1) ((hM q).mpr e2)⟩
        ⟨hn, edge_pair hn hpq ((hN p).mpr ((same p hp).trans e1))
          ((hN q).mpr ((same q hq).trans e2))⟩)
    have hMq : M • q = p := by rw [← hMp, hMM]
    -- the line with the ends `p` and `q` is the common perpendicular
    obtain ⟨s, ⟨hs, es⟩, huniq⟩ := one_line_ends hpq
    have perp : ∀ {k : ℍ → ℍ} {K : GL (Fin 2) ℝ}, IsMirror k →
        (∀ z, k z = K • z) → K • p = q → K • q = p → Perp k s := by
      intro k K hk hK h1 h2
      obtain ⟨S, -, -, hS⟩ := Models.mirror_iff.mp hs
      have hSp := (edge_iff hS p).mp (by rw [es]; simp)
      have hSq := (edge_iff hS q).mp (by rw [es]; simp)
      refine ⟨fun e => hpq ?_, (comm_iff hk).mpr ?_⟩
      · rw [← h2, ← same_edge fun z => (hS z).symm.trans
          ((congrFun e z).symm.trans (hK z)), hSq]
      · have hf : ∀ z, (k ∘ s ∘ k) z = (K * S * K) • z := fun z => by
          rw [mul_smul, mul_smul, ← hK, ← hS, ← hK]; rfl
        have hk' := conj_mirror hs hk
        refine huniq _ ⟨hk', edge_pair hk' hpq ?_ ?_⟩
        · rw [edge_iff hf, mul_smul, mul_smul, h1, hSq, h2]
        · rw [edge_iff hf, mul_smul, mul_smul, h2, hSp, h1]
    refine .inr (.inr ⟨⟨s, hs, perp hm (fun _ => rfl) hMp hMq,
      perp hn (fun _ => rfl) ((same p hp).trans hMp)
        ((same q hq).trans hMq), ?_⟩,
      fun z hz => h z ((hf z).symm.trans hz), fun Ω h1 h2 => ?_⟩)
    · ext Ω
      rw [hedge, hfix, es]
      rfl
    · rw [hM] at h2
      rcases (hfix Ω).mp ((hedge Ω).mp h1) with rfl | rfl
      · exact hpq (h2.symm.trans hMp)
      · exact hpq (hMq.symm.trans h2)

/-- A common end is kept by the product. -/
private lemma end_kept {m n : ℍ → ℍ} {Ω : OnePoint ℝ} (h1 : Ω ∈ edge m)
    (h2 : Ω ∈ edge n) : Ω ∈ edge (n ∘ m) := by
  obtain ⟨g, hg, h1⟩ := h1
  obtain ⟨h, hh, h2⟩ := h2
  exact ⟨h * g, fun z => by rw [mul_smul, ← hg, ← hh]; rfl, by
    rw [mul_smul, h1, h2]⟩

/-- Two different lines with a common point have no common end. -/
private lemma not_point_and_end {m n : ℍ → ℍ} (hm : IsMirror m)
    (hn : IsMirror n) (hmn : m ≠ n) {O : ℍ} (h1 : m O = O) (h2 : n O = O)
    {Ω : OnePoint ℝ} (h3 : Ω ∈ edge m) (h4 : Ω ∈ edge n) : False := by
  have h5 := end_kept h3 h4
  have h6 : n (m O) = O := by rw [h1, h2]
  rcases half_types hm hn hmn with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [h] at h5; exact h5
  · exact h O h6
  · exact h O h6

/-- A mirror exchanges the ends of the lines perpendicular to it. -/
private lemma perp_ends {k s : ℍ → ℍ} (hk : IsMirror k) (hs : IsMirror s)
    (h : Perp k s) {K : GL (Fin 2) ℝ} (hK : ∀ z, k z = K • z)
    {p q : OnePoint ℝ} (es : edge s = {p, q}) : K • p = q := by
  obtain ⟨S, -, -, hS⟩ := Models.mirror_iff.mp hs
  have hp : p ∈ edge s := by rw [es]; simp
  have h1 : K • p ∈ edge s := by
    rw [edge_iff hS, ← mul_smul,
      same_edge (g := S * K) (h := K * S) fun z => ?_, mul_smul,
      (edge_iff hS p).mp hp]
    rw [mul_smul, mul_smul, ← hS, ← hK, ← hS, ← hK]
    exact (congrFun h.2 z).symm
  rw [es] at h1
  refine h1.resolve_left fun h2 => ?_
  obtain ⟨O, ⟨kO, sO⟩, -⟩ := perp_meet hk hs h
  exact not_point_and_end hk hs h.1 kO sO ((edge_iff hK p).mpr h2) hp

/-- The ends of a common perpendicular are kept by the product. -/
private lemma perp_kept {m n s : ℍ → ℍ} (hm : IsMirror m) (hn : IsMirror n)
    (hs : IsMirror s) (h1 : Perp m s) (h2 : Perp n s) :
    edge s ⊆ edge (n ∘ m) := by
  obtain ⟨M, -, -, hM⟩ := Models.mirror_iff.mp hm
  obtain ⟨N, -, -, hN⟩ := Models.mirror_iff.mp hn
  obtain ⟨p, q, -, es⟩ := two_ends hs
  have hf : ∀ z, (n ∘ m) z = (N * M) • z := fun z => by
    rw [mul_smul, ← hM, ← hN]; rfl
  have es' : edge s = {q, p} := by rw [es, Set.pair_comm]
  intro Ω hΩ
  rw [edge_iff hf, mul_smul]
  rw [es] at hΩ
  rcases hΩ with rfl | hΩ
  · rw [perp_ends hm hs h1 hM es, perp_ends hn hs h2 hN es']
  · rw [Set.mem_singleton_iff.mp hΩ, perp_ends hm hs h1 hM es',
      perp_ends hn hs h2 hN es]

/-- A common perpendicular and a common end exclude each other. -/
private lemma not_perp_and_end {m n s : ℍ → ℍ} (hm : IsMirror m)
    (hn : IsMirror n) (hmn : m ≠ n) (hs : IsMirror s) (h1 : Perp m s)
    (h2 : Perp n s) {Ω : OnePoint ℝ} (h3 : Ω ∈ edge m) (h4 : Ω ∈ edge n) :
    False := by
  have h5 := perp_kept hm hn hs h1 h2
  obtain ⟨p, q, hpq, es⟩ := two_ends hs
  rcases half_types hm hn hmn with ⟨⟨O, hO⟩, -⟩ | ⟨⟨c, -, -, h⟩, -⟩
    | ⟨-, -, h⟩
  · exact not_point_and_perp hm hn hs hmn h1 h2 O hO
  · rw [h, es] at h5
    exact hpq ((h5 (by simp : p ∈ _)).trans (h5 (by simp : q ∈ _)).symm)
  · exact h Ω (end_kept h3 h4) h3

/-- **Two lines of the hyperbolic plane** (§3.A; Lučić, §25): two different
lines have a common point, or a common perpendicular, or a common end, and
exactly one of the three. -/
theorem three_positions {m n : ℍ → ℍ} (hm : IsMirror m) (hn : IsMirror n)
    (hmn : m ≠ n) :
    ((∃ O, m O = O ∧ n O = O) ∨
      (∃ s, IsMirror s ∧ Perp m s ∧ Perp n s) ∨
      ∃ Ω, Ω ∈ edge m ∧ Ω ∈ edge n) ∧
    ¬ ((∃ O, m O = O ∧ n O = O) ∧ ∃ s, IsMirror s ∧ Perp m s ∧ Perp n s) ∧
    ¬ ((∃ O, m O = O ∧ n O = O) ∧ ∃ Ω, Ω ∈ edge m ∧ Ω ∈ edge n) ∧
    ¬ ((∃ s, IsMirror s ∧ Perp m s ∧ Perp n s) ∧
      ∃ Ω, Ω ∈ edge m ∧ Ω ∈ edge n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases half_types hm hn hmn with ⟨h, -⟩ | ⟨⟨Ω, h1, h2, -⟩, -⟩ |
      ⟨⟨s, hs, h1, h2, -⟩, -⟩
    · exact .inl h
    · exact .inr (.inr ⟨Ω, h1, h2⟩)
    · exact .inr (.inl ⟨s, hs, h1, h2⟩)
  · rintro ⟨⟨O, hO⟩, s, hs, h1, h2⟩
    exact not_point_and_perp hm hn hs hmn h1 h2 O hO
  · rintro ⟨⟨O, h1, h2⟩, Ω, h3, h4⟩
    exact not_point_and_end hm hn hmn h1 h2 h3 h4
  · rintro ⟨⟨s, hs, h1, h2⟩, Ω, h3, h4⟩
    exact not_perp_and_end hm hn hmn hs h1 h2 h3 h4

/-- **Three motions** (§2, the Reference Point; Lučić, Theorem 31.13). The
product of two different mirrors of the hyperbolic plane is

* a rotation, if the lines have a common point `O`: it keeps `O`, no other
  point, and no point of the edge;
* a translation, if they have a common perpendicular `s`: it keeps no point,
  and on the edge exactly the two ends of `s`;
* the third motion, the horocyclic rotation, if they have a common end `Ω`: it
  keeps no point, and on the edge exactly `Ω`. -/
theorem three_motions {m n : ℍ → ℍ} (hm : IsMirror m) (hn : IsMirror n)
    (hmn : m ≠ n) :
    (∀ O, m O = O → n O = O →
      (∀ z, n (m z) = z ↔ z = O) ∧ edge (n ∘ m) = ∅) ∧
    (∀ s, IsMirror s → Perp m s → Perp n s →
      (∀ z, n (m z) ≠ z) ∧ edge (n ∘ m) = edge s) ∧
    ∀ Ω, Ω ∈ edge m → Ω ∈ edge n →
      (∀ z, n (m z) ≠ z) ∧ edge (n ∘ m) = {Ω} := by
  refine ⟨fun O h1 h2 => ⟨fun z => ⟨fun h => ?_, ?_⟩, ?_⟩,
    fun s hs h1 h2 => ⟨fun z h => ?_, ?_⟩, fun Ω h1 h2 => ⟨fun z h => ?_, ?_⟩⟩
  · obtain ⟨h3, h4⟩ := (common_point hm hn hmn z).mp h
    by_contra hz
    exact hmn (eq_of_two hm hn hz h3 h1 h4 h2)
  · rintro rfl
    rw [h1, h2]
  · rcases half_types hm hn hmn with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd (by rw [h1, h2]) (h O)
    · exact absurd (by rw [h1, h2]) (h O)
  · exact not_point_and_perp hm hn hs hmn h1 h2 z
      ((common_point hm hn hmn z).mp h)
  · rcases half_types hm hn hmn with ⟨⟨O, hO⟩, -⟩ | ⟨⟨c, h3, h4, -⟩, -⟩ |
      ⟨⟨t, ht, -, -, h⟩, -⟩
    · exact absurd hO (not_point_and_perp hm hn hs hmn h1 h2 O)
    · exact (not_perp_and_end hm hn hmn hs h1 h2 h3 h4).elim
    · have h3 := perp_kept hm hn hs h1 h2
      obtain ⟨p, q, hpq, es⟩ := two_ends hs
      rw [h] at h3 ⊢
      rw [es] at h3 ⊢
      exact edge_pair ht hpq (h3 (by simp)) (h3 (by simp))
  · obtain ⟨h3, h4⟩ := (common_point hm hn hmn z).mp h
    exact not_point_and_end hm hn hmn h3 h4 h1 h2
  · have h3 := end_kept h1 h2
    rcases half_types hm hn hmn with ⟨-, h⟩ | ⟨⟨c, -, -, h⟩, -⟩ | ⟨-, -, h⟩
    · rw [h] at h3; exact absurd h3 (Set.notMem_empty Ω)
    · rw [h] at h3 ⊢
      rw [Set.mem_singleton_iff.mp h3]
    · exact absurd h1 (h Ω h3)

/-! ### The translation and the horocyclic rotation -/

/-- An isometry from a matrix of determinant one or minus one. -/
private lemma gl_equiv {g : GL (Fin 2) ℝ}
    (h : g.val.det = 1 ∨ g.val.det = -1) : ∃ e : ℍ ≃ᵢ ℍ, ∀ z, e z = g • z :=
  ⟨⟨⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩,
    Models.isometry_iff.mpr ⟨g, h, fun _ => rfl⟩⟩, fun _ => rfl⟩

/-- An isometry that carries a point of the edge to `∞`. -/
private lemma to_infty (Ω : OnePoint ℝ) : ∃ (g : GL (Fin 2) ℝ) (e : ℍ ≃ᵢ ℍ),
    (∀ z, e z = g • z) ∧ g • Ω = OnePoint.infty ∧
    ∀ {m : ℍ → ℍ}, IsMirror m → (Ω ∈ edge m ↔
      OnePoint.infty ∈ edge (e ∘ m ∘ e.symm)) := by
  obtain ⟨g, hd, hg⟩ : ∃ g : GL (Fin 2) ℝ, g.val.det = 1 ∧
      g • Ω = OnePoint.infty := by
    induction Ω using OnePoint.rec with
    | infty => exact ⟨1, by simp, one_smul _ _⟩
    | coe x =>
      have hd : (!![0, -1; 1, -x] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
        rw [Matrix.det_fin_two_of]; ring
      refine ⟨.mkOfDetNeZero _ (by rw [hd]; exact one_ne_zero), hd, ?_⟩
      rw [OnePoint.smul_some_eq_ite, ite_eq_left]
      change (1 : ℝ) * x + -x = 0
      ring
  obtain ⟨e, he⟩ := gl_equiv (.inl hd)
  have he' : ∀ z, e.symm z = g⁻¹ • z := fun z => by
    rw [e.symm_apply_eq, he, smul_inv_smul]
  refine ⟨g, e, he, hg, fun {m} hm => ?_⟩
  obtain ⟨M, -, -, hM⟩ := Models.mirror_iff.mp hm
  have hf : ∀ z, (e ∘ m ∘ e.symm) z = (g * M * g⁻¹) • z := fun z => by
    rw [mul_smul, mul_smul, ← he', ← hM, ← he]; rfl
  rw [edge_iff hM, edge_iff hf, mul_smul, mul_smul, ← hg, inv_smul_smul,
    (MulAction.injective g).eq_iff]

/-- **The mirror in the vertical line** `Re z = c` of the half-plane (§2). -/
def vertical (c : ℝ) (z : ℍ) : ℍ :=
  ⟨2 * c - conj (z : ℂ), by simp [z.im_pos]⟩

private lemma vertical_coe (c : ℝ) (z : ℍ) :
    (vertical c z : ℂ) = 2 * c - conj (z : ℂ) := rfl

private lemma vertical_unit (c : ℝ) :
    (![-1, 2 * c, 0] : Fin 3 → ℝ) 0 ^ 2 +
      (![-1, 2 * c, 0] : Fin 3 → ℝ) 1 *
        (![-1, 2 * c, 0] : Fin 3 → ℝ) 2 = 1 := by
  simp

private lemma vertical_gl (c : ℝ) :
    vertical c = fun z => gl _ (vertical_unit c) • z := by
  funext z
  refine ((gl_smul _ z _).mpr ?_).symm
  rw [vertical_coe]
  simp
  ring

/-- **The lines with the end `∞`** (§3.A) are the vertical lines of the
half-plane. -/
theorem vertical_iff {m : ℍ → ℍ} :
    IsMirror m ∧ OnePoint.infty ∈ edge m ↔ ∃ c, m = vertical c := by
  constructor
  · rintro ⟨hm, h⟩
    obtain ⟨a, ha, rfl⟩ := normal_exists hm
    rw [edge_infty] at h
    have h3 : a 0 * a 0 = 1 := by rw [h] at ha; linarith
    have a0 : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h3
    refine ⟨-a 1 / (2 * a 0), funext fun z => (gl_smul ha z _).mpr ?_⟩
    have a0' : (a 0 : ℂ) ≠ 0 := by exact_mod_cast a0
    rw [vertical_coe, h]
    push_cast
    field_simp
    ring
  · rintro ⟨c, rfl⟩
    rw [vertical_gl]
    exact ⟨normal_mirror ⟨vertical_unit c, rfl⟩, (edge_infty _).mpr (by simp)⟩

private lemma vertical_zero (z : ℍ) : vertical 0 z = z ↔ z.re = 0 := by
  rw [UpperHalfPlane.ext_iff, vertical_coe, Complex.ext_iff]
  simp
  constructor <;> intro h <;> linarith

private lemma circular_unit (t : ℝ) :
    (![0, Real.exp t, (Real.exp t)⁻¹] : Fin 3 → ℝ) 0 ^ 2 +
    (![0, Real.exp t, (Real.exp t)⁻¹] : Fin 3 → ℝ) 1 *
      (![0, Real.exp t, (Real.exp t)⁻¹] : Fin 3 → ℝ) 2 = 1 := by
  simp [(Real.exp_pos t).ne']

/-- The mirror `z ↦ e^{2t} / conj z` in the half-circle `|z| = e^t`. -/
private noncomputable def circular (t : ℝ) (z : ℍ) : ℍ :=
  gl _ (circular_unit t) • z

private lemma circular_coe (t : ℝ) (z : ℍ) :
    (circular t z : ℂ) = Real.exp t ^ 2 / conj (z : ℂ) := by
  have h := (gl_smul (circular_unit t) z _).mp rfl
  change _ = (circular t z : ℂ) * _ at h
  have hz : conj (z : ℂ) ≠ 0 := (map_ne_zero _).mpr z.ne_zero
  have hr : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
  rw [eq_div_iff hz]
  simp only [Matrix.cons_val, ofReal_zero, zero_mul, zero_add, sub_zero,
    ofReal_inv] at h
  have h1 : (Real.exp t : ℂ) * _ = Real.exp t * _ := congrArg _ h
  have h2 : (Real.exp t : ℂ) *
      (circular t z * ((Real.exp t : ℂ)⁻¹ * conj (z : ℂ))) =
        circular t z * conj (z : ℂ) := by
    field_simp
  rw [h2] at h1
  rw [← h1, sq]

/-- It is perpendicular to the imaginary axis. -/
private lemma circular_perp (t : ℝ) :
    IsMirror (circular t) ∧ Perp (circular t) (vertical 0) := by
  refine ⟨normal_mirror ⟨circular_unit t, rfl⟩, fun h => ?_, funext fun w =>
    UpperHalfPlane.ext ?_⟩
  · let w : ℍ := ⟨⟨1, 1⟩, one_pos⟩
    have h1 : (circular t w : ℂ) = vertical 0 w := by rw [h]
    have hw : (w : ℂ) = 1 + I := by
      change (⟨1, 1⟩ : ℂ) = _
      apply Complex.ext <;> simp
    have hz : conj (w : ℂ) ≠ 0 := (map_ne_zero _).mpr w.ne_zero
    rw [circular_coe, vertical_coe, div_eq_iff hz, hw] at h1
    have h2 := congrArg im h1
    simp [sq] at h2
    norm_num at h2
  · simp only [Function.comp_apply]
    rw [circular_coe, vertical_coe, vertical_coe, circular_coe]
    simp only [ofReal_zero, mul_zero, zero_sub, map_neg, conj_conj, map_div₀,
      map_pow, conj_ofReal, div_neg]

/-- **The translation of the hyperbolic plane** (§2, the Reference Point). The
axes of the mirrors `m`, `n` are perpendicular to the line `s` at `A` and at
`B`. Up to an isometry `e` that carries `s` to the imaginary axis, the product
of the two mirrors is the dilation `z ↦ e^{2d} z`, where `d` is the distance
from `A` to `B`. -/
theorem half_translation {m n s : ℍ → ℍ} (hm : IsMirror m)
    (hn : IsMirror n) (hs : IsMirror s) (hms : Perp m s) (hns : Perp n s)
    {A B : ℍ} (hA : m A = A ∧ s A = A) (hB : n B = B ∧ s B = B) :
    ∃ e : ℍ ≃ᵢ ℍ, (∀ z, s z = z ↔ (e z).re = 0) ∧
      ∀ z, (e (n (m z)) : ℂ) = Real.exp (2 * dist A B) * e z := by
  -- a second point `P` of `s`, which is `B` when `B ≠ A`
  obtain ⟨P, sP, hAP, hP⟩ : ∃ P, s P = P ∧ A ≠ P ∧ (B = A ∨ B = P) := by
    by_cases h : A = B
    · obtain ⟨-, -, p, q, hpq, hp, hq⟩ := id hs
      by_cases hp' : A = p
      · exact ⟨q, hq, fun e => hpq (hp'.symm.trans e), .inl h.symm⟩
      · exact ⟨p, hp, hp', .inl h.symm⟩
    · exact ⟨B, hB.2, h, .inr rfl⟩
  let i (t : ℝ) : ℍ := ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩
  have hi : ∀ t u, dist (i t) (i u) = |t - u| := fun t u => by
    rw [UpperHalfPlane.dist_of_re_eq (show (i t).re = (i u).re from rfl),
      Real.dist_eq]
    change |Real.log (Real.exp t) - Real.log (Real.exp u)| = _
    rw [Real.log_exp, Real.log_exp]
  obtain ⟨e, eA, eP⟩ := move_segment (P := A) (Q := P) (A := i 0)
    (B := i (dist A P))
    (by rw [hi, zero_sub, abs_neg, abs_of_nonneg dist_nonneg])
  have eB : e B = i (dist A B) := by
    rcases hP with h | h
    · rw [h, dist_self, eA]
    · rw [h, eP]
  have hv := (vertical_iff.mpr ⟨0, rfl⟩).1
  have hiv : ∀ t, vertical 0 (i t) = i t := fun t => (vertical_zero _).mpr rfl
  -- the images of the three mirrors
  have im : ∀ {k : ℍ → ℍ} {Q : ℍ}, k Q = Q →
      (e ∘ k ∘ e.symm) (e Q) = e Q := by
    intro k Q h; simp [h]
  have es : e ∘ s ∘ e.symm = vertical 0 := by
    refine eq_of_two (moved_mirror hs e).1 hv (fun h => hAP (e.injective h))
      (im hA.2) (im sP) ?_ ?_
    · rw [eA]; exact hiv _
    · rw [eP]; exact hiv _
  have key : ∀ {k : ℍ → ℍ} {Q : ℍ} {t : ℝ}, IsMirror k → Perp k s → k Q = Q →
      e Q = i t → ∀ z, (e (k z) : ℂ) = Real.exp t ^ 2 / conj (e z : ℂ) := by
    intro k Q t hk pk hQ eQ z
    have h1 : e ∘ k ∘ e.symm = circular t := by
      refine perp_unique hv (moved_mirror hk e).1 (circular_perp t).1
        (A := i t) ?_ (circular_perp t).2 (by rw [← eQ]; exact im hQ) ?_
      · rw [← es]
        refine ⟨fun h => pk.1 (funext fun w => e.injective ?_),
          funext fun w => ?_⟩
        · simpa using congrFun h (e w)
        · simpa using congrArg e (congrFun pk.2 (e.symm w))
      · refine UpperHalfPlane.ext ?_
        have h0 : (i t : ℂ) = Real.exp t * I := by
          change (⟨0, Real.exp t⟩ : ℂ) = _
          apply Complex.ext <;> simp [Complex.exp_ofReal_re]
        have hr : (Real.exp t : ℂ) ≠ 0 := by
          exact_mod_cast (Real.exp_pos t).ne'
        rw [circular_coe, h0, map_mul, conj_ofReal, conj_I]
        field_simp
        rw [I_sq]
    have h2 := congrFun h1 (e z)
    simp only [Function.comp_apply, IsometryEquiv.symm_apply_apply] at h2
    rw [h2, circular_coe]
  refine ⟨e, fun z => ?_, fun z => ?_⟩
  · rw [← vertical_zero, ← es]
    simp
  · rw [key hn hns hB.1 eB, key hm hms hA.1 eA, Real.exp_zero]
    have hz : conj (e z : ℂ) ≠ 0 := (map_ne_zero _).mpr (e z).ne_zero
    have hz' : (e z : ℂ) ≠ 0 := (e z).ne_zero
    simp only [ofReal_one, one_pow, map_div₀, map_one, conj_conj]
    rw [show 2 * dist A B = dist A B + dist A B by ring, Real.exp_add]
    push_cast
    field_simp

/-- **The horocyclic rotation** (§2, the Reference Point; Lučić, Theorem
31.13). Two different lines with a common end have, up to an isometry `e`,
always the same position: the first mirror is `z ↦ -conj z`, the second is
`z ↦ 2 - conj z`, and the product is `z ↦ z + 2`. -/
theorem horocyclic {m n : ℍ → ℍ} (hm : IsMirror m) (hn : IsMirror n)
    (hmn : m ≠ n) {Ω : OnePoint ℝ} (h1 : Ω ∈ edge m) (h2 : Ω ∈ edge n) :
    ∃ e : ℍ ≃ᵢ ℍ, ∀ z, (e (m z) : ℂ) = -conj (e z : ℂ) ∧
      (e (n z) : ℂ) = 2 - conj (e z : ℂ) ∧ (e (n (m z)) : ℂ) = e z + 2 := by
  obtain ⟨-, e, -, -, he⟩ := to_infty Ω
  obtain ⟨p, hp⟩ := vertical_iff.mp ⟨(moved_mirror hm e).1, (he hm).mp h1⟩
  obtain ⟨q, hq⟩ := vertical_iff.mp ⟨(moved_mirror hn e).1, (he hn).mp h2⟩
  have hm' : ∀ z, e (m z) = vertical p (e z) := fun z => by
    rw [← hp]; simp
  have hn' : ∀ z, e (n z) = vertical q (e z) := fun z => by
    rw [← hq]; simp
  have hpq : q - p ≠ 0 := fun h => hmn (funext fun z => e.injective (by
    rw [hm', hn', sub_eq_zero.mp h]))
  -- the map `z ↦ (z - p) / (q - p)`, or `z ↦ (conj z - p) / (q - p)`
  obtain ⟨f, hf⟩ : ∃ f : ℍ ≃ᵢ ℍ,
      (∀ z, (f z : ℂ) = ((z : ℂ) - p) / (q - p : ℝ)) ∨
      ∀ z, (f z : ℂ) = (conj (z : ℂ) - p) / (q - p : ℝ) := by
    set d := q - p with hd
    have hk : 0 < √|d| := Real.sqrt_pos.mpr (abs_pos.mpr hpq)
    set k := (√|d|)⁻¹ with hkd
    have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hk).ne'
    have hk2 : k * k * |d| = 1 := by
      rw [hkd, ← mul_inv, Real.mul_self_sqrt (abs_nonneg d),
        inv_mul_cancel₀ (abs_pos.mpr hpq).ne']
    have hdet : (!![k, -(k * p); 0, k * d] : Matrix (Fin 2) (Fin 2) ℝ).det =
        k * k * d := by rw [Matrix.det_fin_two_of]; ring
    have hne :
        (!![k, -(k * p); 0, k * d] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_self_ne_zero.mpr (inv_pos.mpr hk).ne') hpq
    set g : GL (Fin 2) ℝ := .mkOfDetNeZero _ hne with hg
    rcases lt_or_gt_of_ne hpq with h | h
    · have hg1 : g.val.det = -1 := by
        change (!![k, -(k * p); 0, k * d] : Matrix (Fin 2) (Fin 2) ℝ).det = -1
        rw [abs_of_neg h] at hk2
        rw [hdet]; linarith
      obtain ⟨f, hf⟩ := gl_equiv (.inr hg1)
      refine ⟨f, .inr fun z => ?_⟩
      rw [hf, coe_neg hg1]
      change ((k : ℂ) * conj (z : ℂ) + (-(k * p) : ℝ)) /
        ((0 : ℝ) * conj (z : ℂ) + (k * d : ℝ)) = _
      push_cast
      rw [zero_mul, zero_add, show (k : ℂ) * conj (z : ℂ) + -(k * p) =
        k * (conj (z : ℂ) - p) by ring, mul_div_mul_left _ _ k0]
    · have hg1 : g.val.det = 1 := by
        change (!![k, -(k * p); 0, k * d] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
        rw [abs_of_pos h] at hk2
        rw [hdet]; linarith
      obtain ⟨f, hf⟩ := gl_equiv (.inl hg1)
      refine ⟨f, .inl fun z => ?_⟩
      rw [hf, (IntroAffine.half_plane_action hg1 z 0).1]
      change ((k : ℂ) * (z : ℂ) + (-(k * p) : ℝ)) /
        ((0 : ℝ) * (z : ℂ) + (k * d : ℝ)) = _
      push_cast
      rw [zero_mul, zero_add, show (k : ℂ) * (z : ℂ) + -(k * p) =
        k * ((z : ℂ) - p) by ring, mul_div_mul_left _ _ k0]
  have hd : ((q - p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpq
  refine ⟨e.trans f, ?_⟩
  have key : ∀ z, (f (e (m z)) : ℂ) = -conj (f (e z) : ℂ) ∧
      (f (e (n z)) : ℂ) = 2 - conj (f (e z) : ℂ) := by
    intro z
    rw [hm', hn']
    rcases hf with hf | hf <;>
    · rw [hf, hf, hf, vertical_coe, vertical_coe]
      simp only [map_div₀, map_sub, map_mul, conj_conj, conj_ofReal,
        map_ofNat]
      constructor <;> field_simp <;> push_cast <;> ring
  intro z
  refine ⟨(key z).1, (key z).2, ?_⟩
  change (f (e (n (m z))) : ℂ) = f (e z) + 2
  rw [(key _).2, (key z).1, map_neg, conj_conj]
  ring

/-- **The worked example of the third motion** (§2): the mirrors `z ↦ -conj z`
and `z ↦ 2 - conj z` give `z ↦ z + 2`, which keeps no point of the half-plane
and exactly one point of the edge, `∞`. -/
theorem horocyclic_example : IsMirror (vertical 0) ∧ IsMirror (vertical 1) ∧
    (∀ z, (vertical 1 (vertical 0 z) : ℂ) = z + 2 ∧
      vertical 1 (vertical 0 z) ≠ z) ∧
    edge (vertical 1 ∘ vertical 0) = {OnePoint.infty} := by
  obtain ⟨h0, e0⟩ := vertical_iff.mpr ⟨0, rfl⟩
  obtain ⟨h1, e1⟩ := vertical_iff.mpr ⟨1, rfl⟩
  have hz : ∀ z, (vertical 1 (vertical 0 z) : ℂ) = z + 2 := fun z => by
    rw [vertical_coe, vertical_coe]
    simp
    ring
  have hne : vertical 0 ≠ vertical 1 := fun h => by
    have := congrArg (fun w : ℍ => (w : ℂ))
      (congrFun h (vertical 0 UpperHalfPlane.I))
    simp only [vertical_coe] at this
    norm_num at this
  obtain ⟨h2, h3⟩ := (three_motions h0 h1 hne).2.2 _ e0 e1
  exact ⟨h0, h1, fun z => ⟨hz z, h2 z⟩, h3⟩

/-! ### The pencils of the hyperbolic plane -/

/-- The mirrors with the end `Ω` are those whose normals are orthogonal to one
vector. -/
private lemma edge_normal (Ω : OnePoint ℝ) : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
    ∀ {a : Fin 3 → ℝ} {m : ℍ → ℍ}, HalfNormal a m →
      (Ω ∈ edge m ↔ a ⬝ᵥ w = 0) := by
  induction Ω using OnePoint.rec with
  | infty =>
    refine ⟨![0, 0, 1], fun h => by simpa using congrFun h 2, ?_⟩
    rintro a m ⟨h, rfl⟩
    rw [edge_infty]
    simp [dotProduct, Fin.sum_univ_three]
  | coe x =>
    refine ⟨![-2 * x, -1, x ^ 2], fun h => by simpa using congrFun h 1, ?_⟩
    rintro a m ⟨h, rfl⟩
    rw [edge_real]
    have : a ⬝ᵥ ![-2 * x, -1, x ^ 2] = a 2 * x ^ 2 - 2 * a 0 * x - a 1 := by
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [this]

/-- **The parabolic pencil** (§3.A; Lučić, §25): the lines with a common end
form a pencil. -/
theorem end_pencil (Ω : OnePoint ℝ) :
    IsPencil {m : ℍ → ℍ | IsMirror m ∧ Ω ∈ edge m} := by
  obtain ⟨w, w0, hw⟩ := edge_normal Ω
  refine ⟨fun a ha => ha.1, ?_, ?_⟩
  · rintro a ⟨ha, h1⟩ b ⟨hb, h2⟩ c ⟨hc, h3⟩
    obtain ⟨α, hα⟩ := normal_exists ha
    obtain ⟨β, hβ⟩ := normal_exists hb
    obtain ⟨γ, hγ⟩ := normal_exists hc
    rw [halfNormals.three hα hβ hγ]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, w0, ?_⟩
    ext i
    fin_cases i
    · exact (hw hα).mp h1
    · exact (hw hβ).mp h2
    · exact (hw hγ).mp h3
  · intro p hp h
    -- two different lines with the end `Ω`
    obtain ⟨a, b, hab, ⟨ha, h1⟩, hb, h2⟩ : ∃ a b : ℍ → ℍ, a ≠ b ∧
        (IsMirror a ∧ Ω ∈ edge a) ∧ IsMirror b ∧ Ω ∈ edge b := by
      obtain ⟨u, v, hu, hv, huv⟩ :
          ∃ u v : OnePoint ℝ, Ω ≠ u ∧ Ω ≠ v ∧ u ≠ v := by
        induction Ω using OnePoint.rec with
        | infty =>
          exact ⟨((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ),
            OnePoint.infty_ne_coe _, OnePoint.infty_ne_coe _, fun e =>
              zero_ne_one (OnePoint.coe_injective e)⟩
        | coe x =>
          refine ⟨((x + 1 : ℝ) : OnePoint ℝ), OnePoint.infty, fun e => ?_,
            OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
          have := OnePoint.coe_injective e
          linarith
      obtain ⟨a, ⟨ha, ea⟩, -⟩ := one_line_ends hu
      obtain ⟨b, ⟨hb, eb⟩, -⟩ := one_line_ends hv
      refine ⟨a, b, ?_, ⟨ha, by rw [ea]; simp⟩, hb, by rw [eb]; simp⟩
      rintro rfl
      have h3 : v ∈ ({Ω, u} : Set (OnePoint ℝ)) := by rw [← ea, eb]; simp
      rcases h3 with h3 | h3
      · exact hv h3.symm
      · exact huv (Set.mem_singleton_iff.mp h3).symm
    obtain ⟨α, hα⟩ := normal_exists ha
    obtain ⟨β, hβ⟩ := normal_exists hb
    obtain ⟨π, hπ⟩ := normal_exists hp
    have h3 := h a ⟨ha, h1⟩ b ⟨hb, h2⟩
    rw [halfNormals.three hα hβ hπ] at h3
    obtain ⟨r, s, e⟩ := Normals.combination
      (halfNormals.independent hα hβ hab) h3
    refine ⟨hp, (hw hπ).mpr ?_⟩
    rw [e, add_dotProduct, smul_dotProduct, smul_dotProduct, (hw hα).mp h1,
      (hw hβ).mp h2]
    simp

/-- **The pencils of the hyperbolic plane** (§3.A; Lučić, §16 and §25): the
lines through a point, the lines perpendicular to a line, and the lines with a
common end; there are no others. -/
theorem half_pencils {P : Set (ℍ → ℍ)} : IsPencil P ↔
    (∃ O, P = {m | IsMirror m ∧ m O = O}) ∨
    (∃ s, IsMirror s ∧ P = {m | IsMirror m ∧ Perp m s}) ∨
      ∃ Ω, P = {m | IsMirror m ∧ Ω ∈ edge m} := by
  constructor
  · intro hP
    obtain ⟨a, ha, b, hb, hab⟩ := two_lines hP
    have hA := hP.1 a ha
    have hB := hP.1 b hb
    have one : ∀ {Q : Set (ℍ → ℍ)}, IsPencil Q ∧ a ∈ Q ∧ b ∈ Q → P = Q :=
      fun h => (one_pencil hA hB hab).unique ⟨hP, ha, hb⟩ h
    rcases (three_positions hA hB hab).1 with ⟨O, h1, h2⟩ | ⟨s, hs, h1, h2⟩ |
      ⟨Ω, h1, h2⟩
    · exact .inl ⟨O, one ⟨point_pencil O, ⟨hA, h1⟩, hB, h2⟩⟩
    · exact .inr (.inl ⟨s, hs, one ⟨perp_pencil hs, ⟨hA, h1⟩, hB, h2⟩⟩)
    · exact .inr (.inr ⟨Ω, one ⟨end_pencil Ω, ⟨hA, h1⟩, hB, h2⟩⟩)
  · rintro (⟨O, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨Ω, rfl⟩)
    · exact point_pencil O
    · exact perp_pencil hs
    · exact end_pencil Ω

/-- **The three kinds of pencils are different** in the hyperbolic plane
(§3.A): no pencil is of two kinds. -/
theorem one_kind {P : Set (ℍ → ℍ)} (hP : IsPencil P) :
    ¬ ((∃ O, P = {m | IsMirror m ∧ m O = O}) ∧
      ∃ s, IsMirror s ∧ P = {m | IsMirror m ∧ Perp m s}) ∧
    ¬ ((∃ O, P = {m | IsMirror m ∧ m O = O}) ∧
      ∃ Ω, P = {m | IsMirror m ∧ Ω ∈ edge m}) ∧
    ¬ ((∃ s, IsMirror s ∧ P = {m | IsMirror m ∧ Perp m s}) ∧
      ∃ Ω, P = {m | IsMirror m ∧ Ω ∈ edge m}) := by
  obtain ⟨a, ha, b, hb, hab⟩ := two_lines hP
  obtain ⟨-, h1, h2, h3⟩ := three_positions (hP.1 a ha) (hP.1 b hb) hab
  have get : ∀ {Q : (ℍ → ℍ) → Prop}, P = {m | IsMirror m ∧ Q m} →
      Q a ∧ Q b := by
    intro Q h
    rw [h] at ha hb
    exact ⟨ha.2, hb.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨O, h4⟩, s, hs, h5⟩
    exact h1 ⟨⟨O, get h4⟩, s, hs, get h5⟩
  · rintro ⟨⟨O, h4⟩, Ω, h5⟩
    exact h2 ⟨⟨O, get h4⟩, Ω, get h5⟩
  · rintro ⟨⟨s, hs, h4⟩, Ω, h5⟩
    exact h3 ⟨⟨s, hs, get h4⟩, Ω, get h5⟩

/-- **When do three mirrors make one mirror?** (§3.A) In the hyperbolic plane
exactly when the three lines have a common point, a common perpendicular or a
common end. So the altitudes of a triangle (`altitudes_pencil`) have one of
the three. -/
theorem half_three_lines {a b c : ℍ → ℍ} (ha : IsMirror a) (hb : IsMirror b)
    (hc : IsMirror c) : IsMirror (c ∘ b ∘ a) ↔
      (∃ O, a O = O ∧ b O = O ∧ c O = O) ∨
      (∃ s, IsMirror s ∧ Perp a s ∧ Perp b s ∧ Perp c s) ∨
      ∃ Ω, Ω ∈ edge a ∧ Ω ∈ edge b ∧ Ω ∈ edge c := by
  rw [in_one_pencil ha hb hc]
  constructor
  · rintro ⟨P, hP, h1, h2, h3⟩
    rcases half_pencils.mp hP with ⟨O, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨Ω, rfl⟩
    · exact .inl ⟨O, h1.2, h2.2, h3.2⟩
    · exact .inr (.inl ⟨s, hs, h1.2, h2.2, h3.2⟩)
    · exact .inr (.inr ⟨Ω, h1.2, h2.2, h3.2⟩)
  · rintro (⟨O, h1, h2, h3⟩ | ⟨s, hs, h1, h2, h3⟩ | ⟨Ω, h1, h2, h3⟩)
    · exact ⟨_, point_pencil O, ⟨ha, h1⟩, ⟨hb, h2⟩, hc, h3⟩
    · exact ⟨_, perp_pencil hs, ⟨ha, h1⟩, ⟨hb, h2⟩, hc, h3⟩
    · exact ⟨_, end_pencil Ω, ⟨ha, h1⟩, ⟨hb, h2⟩, hc, h3⟩

/-- **Three mirrors and three matrices** (§3.A). In the hyperbolic plane the
product of three mirrors is a mirror exactly when their matrices, of
determinant `-1` and trace `0`, are linearly dependent. -/
theorem half_three_iff {A B C : GL (Fin 2) ℝ}
    (hA : A.val.det = -1 ∧ A.val.trace = 0)
    (hB : B.val.det = -1 ∧ B.val.trace = 0)
    (hC : C.val.det = -1 ∧ C.val.trace = 0) :
    IsMirror (fun z : ℍ => C • B • A • z) ↔
      ¬ LinearIndependent ℝ ![A.val, B.val, C.val] := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := mat
      map_add' := fun a b => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mat]; ring
      map_smul' := fun r a => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mat] }
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr fun a b h =>
    mat_inj h
  have key : ∀ {A : GL (Fin 2) ℝ}, A.val.trace = 0 →
      ∃ a : Fin 3 → ℝ, A.val = mat a := by
    intro A h
    rw [Matrix.trace_fin_two] at h
    refine ⟨![A.val 0 0, A.val 0 1, A.val 1 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
    linarith
  obtain ⟨a, ha⟩ := key hA.2
  obtain ⟨b, hb⟩ := key hB.2
  obtain ⟨c, hc⟩ := key hC.2
  rw [half_three hA.1 hB.1 hC.1, ha, hb, hc, mat_trace_three, neg_eq_zero,
    dependent_iff, not_iff_not]
  have e : (![mat a, mat b, mat c] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) =
      L ∘ ![a, b, c] := by
    ext i
    fin_cases i <;> rfl
  rw [e, LinearMap.linearIndependent_iff L hL]

/-- An isometry that carries the real point `x` of the edge to `∞`: the map
`z ↦ -1 / (z - x)`. -/
private lemma real_to_infty (x : ℝ) : ∃ e : ℍ ≃ᵢ ℍ,
    (∀ z, (e z).im = z.im / ((z.re - x) ^ 2 + z.im ^ 2)) ∧
    ∀ {m : ℍ → ℍ}, IsMirror m → ((x : OnePoint ℝ) ∈ edge m ↔
      OnePoint.infty ∈ edge (e ∘ m ∘ e.symm)) := by
  have hd : (!![0, -1; 1, -x] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two_of]; ring
  let g : GL (Fin 2) ℝ := .mkOfDetNeZero _ (by rw [hd]; exact one_ne_zero)
  have hg : g.val.det = 1 := hd
  obtain ⟨e, he⟩ := gl_equiv (.inl hg)
  refine ⟨e, fun z => ?_, fun {m} hm => ?_⟩
  · have h1 := (IntroAffine.half_plane_action hg z 0).1
    rw [← he] at h1
    have h2 : (e z : ℂ) = -1 / ((z : ℂ) - x) := by
      rw [h1]
      change (((0 : ℝ) : ℂ) * z + ((-1 : ℝ) : ℂ)) /
        (((1 : ℝ) : ℂ) * z + ((-x : ℝ) : ℂ)) = _
      push_cast
      ring_nf
    have h3 := congrArg im h2
    rw [div_im, normSq_apply] at h3
    simp at h3
    rw [h3]
    ring
  · have hx : g • (x : OnePoint ℝ) = OnePoint.infty := by
      rw [OnePoint.smul_some_eq_ite, ite_eq_left]
      change (1 : ℝ) * x + -x = 0
      ring
    have he' : ∀ z, e.symm z = g⁻¹ • z := fun z => by
      rw [e.symm_apply_eq, he, smul_inv_smul]
    obtain ⟨M, -, -, hM⟩ := Models.mirror_iff.mp hm
    have hf : ∀ z, (e ∘ m ∘ e.symm) z = (g * M * g⁻¹) • z := fun z => by
      rw [mul_smul, mul_smul, ← he', ← hM, ← he]; rfl
    rw [edge_iff hM, edge_iff hf, mul_smul, mul_smul, ← hx, inv_smul_smul,
      (MulAction.injective g).eq_iff]

/-- **The epicycles of a parabolic pencil are horocycles** (§3.B; Lučić, §25).
For the lines with the end `∞` they are the lines `Im z = const`; for the
lines with the real end `x` they are the circles `|z - (x + r i)| = r`, which
touch the edge at `x`. -/
theorem horocycle_epicycle (A : ℍ) :
    epicycle {m | IsMirror m ∧ OnePoint.infty ∈ edge m} A =
      {z | z.im = A.im} ∧
    ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧
      epicycle {m | IsMirror m ∧ (x : OnePoint ℝ) ∈ edge m} A =
        {z | (z.re - x) ^ 2 + (z.im - r) ^ 2 = r ^ 2} := by
  have him : ∀ c z, (vertical c z).im = z.im := fun c z => by
    rw [← UpperHalfPlane.coe_im, vertical_coe]; simp
  have top : ∀ A : ℍ, epicycle {m | IsMirror m ∧ OnePoint.infty ∈ edge m} A =
      {z | z.im = A.im} := by
    intro A
    ext z
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨c, rfl⟩ := vertical_iff.mp hm
      exact him c A
    · intro hz
      refine ⟨_, vertical_iff.mpr ⟨(z.re + A.re) / 2, rfl⟩, ?_⟩
      refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
      · rw [vertical_coe]; simp; ring
      · exact (him _ A).trans hz.symm
  refine ⟨top A, fun x => ?_⟩
  obtain ⟨e, he, hedge⟩ := real_to_infty x
  have hy := A.im_pos
  refine ⟨((A.re - x) ^ 2 + A.im ^ 2) / (2 * A.im), by positivity, ?_⟩
  have carry : ∀ z,
      z ∈ epicycle {m | IsMirror m ∧ (x : OnePoint ℝ) ∈ edge m} A ↔
        e z ∈ epicycle {m | IsMirror m ∧ OnePoint.infty ∈ edge m} (e A) := by
    intro z
    constructor
    · rintro ⟨m, ⟨hm, h⟩, rfl⟩
      exact ⟨_, ⟨(moved_mirror hm e).1, (hedge hm).mp h⟩, by simp⟩
    · rintro ⟨m, ⟨hm, h⟩, hz⟩
      have h1 := (moved_mirror hm e.symm).1
      have h2 : e ∘ (e.symm ∘ m ∘ e.symm.symm) ∘ e.symm = m :=
        funext fun w => by simp
      refine ⟨_, ⟨h1, (hedge h1).mpr (by rw [h2]; exact h)⟩, ?_⟩
      simp [hz]
  ext z
  rw [carry, top]
  change (e z).im = (e A).im ↔ (z.re - x) ^ 2 + (z.im - _) ^ 2 = _ ^ 2
  have hz := z.im_pos
  rw [he, he, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    field_simp
    linear_combination (-4 * A.im) * h
  · intro h
    field_simp at h
    refine mul_left_cancel₀ (mul_pos four_pos hy).ne' ?_
    linear_combination -h

/-! ### Triangles without a circumcircle and without an orthocentre -/

/-- **The distance from the imaginary axis** (§3.B) is `arsinh (|x| / y)`, so
the equidistant curves of this line are the rays from `0`. -/
theorem axis_distance (z : ℍ) :
    Metric.infDist z {w : ℍ | w.re = 0} = Real.arsinh (|z.re| / z.im) := by
  have hy := z.im_pos
  set R := √(z.re ^ 2 + z.im ^ 2) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hc : Real.cosh (Real.arsinh (|z.re| / z.im)) = R / z.im := by
    rw [Real.cosh_arsinh, div_pow, sq_abs, hR]
    rw [show 1 + z.re ^ 2 / z.im ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 by
      field_simp; ring, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hy.le]
  have h0 : 0 ≤ Real.arsinh (|z.re| / z.im) :=
    Real.arsinh_nonneg_iff.mpr (by positivity)
  have hle : ∀ w : ℍ, w.re = 0 → Real.arsinh (|z.re| / z.im) ≤ dist z w := by
    intro w hw
    have h1 : Real.cosh (Real.arsinh (|z.re| / z.im)) ≤
        Real.cosh (dist z w) := by
      rw [hc, UpperHalfPlane.cosh_dist', hw, sub_zero, ← hR2]
      have hv := w.im_pos
      rw [div_le_div_iff₀ hy (by positivity)]
      nlinarith [mul_nonneg hy.le (sq_nonneg (R - w.im))]
    rw [Real.cosh_le_cosh, abs_of_nonneg h0, abs_of_nonneg dist_nonneg] at h1
    exact h1
  let w₀ : ℍ := ⟨⟨0, R⟩, hR0⟩
  have hw₀ : dist z w₀ = Real.arsinh (|z.re| / z.im) := by
    have h1 : Real.cosh (dist z w₀) =
        Real.cosh (Real.arsinh (|z.re| / z.im)) := by
      rw [hc, UpperHalfPlane.cosh_dist']
      change ((z.re - 0) ^ 2 + z.im ^ 2 + R ^ 2) / (2 * z.im * R) = _
      rw [sub_zero, ← hR2]
      field_simp
      ring
    exact Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr dist_nonneg)
      (Set.mem_Ici.mpr h0) h1
  refine le_antisymm ?_ ?_
  · rw [← hw₀]
    exact Metric.infDist_le_dist_of_mem (show w₀.re = 0 from rfl)
  · exact (Metric.le_infDist ⟨w₀, rfl⟩).mpr fun w hw => hle w hw

/-- The perpendicular bisector of two points of the ray `y = x`. -/
private lemma diagonal {D E : ℍ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s ≠ t) (hD : (D : ℂ) = s + s * I) (hE : (E : ℂ) = t + t * I) :
    (∀ z : ℍ, dist z D = dist z E ↔ ‖(z : ℂ)‖ ^ 2 = 2 * s * t) ∧
    ∀ m, IsMirror m → m D = E → Perp m (vertical 0) := by
  have D1 : D.re = s := by simpa using congrArg re hD
  have D2 : D.im = s := by simpa using congrArg im hD
  have E1 : E.re = t := by simpa using congrArg re hE
  have E2 : E.im = t := by simpa using congrArg im hE
  have key : ∀ z : ℍ, dist z D = dist z E ↔ ‖(z : ℂ)‖ ^ 2 = 2 * s * t := by
    intro z
    have hy := z.im_pos
    have h1 : dist z D = dist z E ↔
        Real.cosh (dist z D) = Real.cosh (dist z E) :=
      (Real.cosh_strictMonoOn.injOn.eq_iff (Set.mem_Ici.mpr dist_nonneg)
        (Set.mem_Ici.mpr dist_nonneg)).symm
    rw [h1, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', D1, D2, E1,
      E2, div_eq_div_iff (by positivity) (by positivity), Complex.sq_norm,
      normSq_apply]
    change _ ↔ z.re * z.re + z.im * z.im = _
    have h2 : 2 * z.im * (t - s) ≠ 0 :=
      mul_ne_zero (by positivity) (sub_ne_zero.mpr hst.symm)
    constructor
    · intro h
      refine mul_left_cancel₀ h2 ?_
      linear_combination h
    · intro h
      linear_combination (2 * z.im * (t - s)) * h
  refine ⟨key, fun m hm h => ?_⟩
  have hv := (vertical_iff.mpr ⟨0, rfl⟩).1
  have hDE : D ≠ E := fun e => hst (by rw [← D1, ← E1, e])
  have ha := (bisector hDE).2 m hm h
  have hm' : ∀ z, z ∈ axis m ↔ ‖(z : ℂ)‖ ^ 2 = 2 * s * t := fun z => by
    rw [ha]; exact key z
  have hn : ∀ z, ‖(vertical 0 z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => by
    rw [vertical_coe, ofReal_zero, mul_zero, zero_sub, norm_neg, norm_conj]
  refine Perp.symm ((perp_iff hv hm).mpr ⟨fun e => ?_, ?_⟩)
  · have h1 := congrArg UpperHalfPlane.re h
    rw [← e, E1] at h1
    have h2 : (vertical 0 D).re = -D.re := by
      rw [← UpperHalfPlane.coe_re, vertical_coe]; simp
    rw [h2, D1] at h1
    linarith
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hm', hn]
      exact (hm' w).mp hw
    · intro hz
      exact ⟨vertical 0 z, (hm' _).mpr (by rw [hn]; exact (hm' z).mp hz),
        mirror_mirror hv z⟩

/-- **The worked example of a triangle without a circumcircle** (§3.B): the
points `1 + i`, `2 + 2i`, `3 + 3i` of the half-plane. The perpendicular
bisectors of the sides are the half-circles `|z|² = 4, 6, 12`, so no point is
equally far from all three; the imaginary axis is perpendicular to the three
bisectors, and all three points lie at the distance `arsinh 1` from it. -/
theorem no_circle_example {A B C : ℍ} (hA : (A : ℂ) = 1 + I)
    (hB : (B : ℂ) = 2 + 2 * I) (hC : (C : ℂ) = 3 + 3 * I) :
    (∀ z : ℍ, (dist z A = dist z B ↔ ‖(z : ℂ)‖ ^ 2 = 4) ∧
      (dist z A = dist z C ↔ ‖(z : ℂ)‖ ^ 2 = 6) ∧
      (dist z B = dist z C ↔ ‖(z : ℂ)‖ ^ 2 = 12)) ∧
    (¬ ∃ O, dist O A = dist O B ∧ dist O A = dist O C) ∧
    (∀ m, IsMirror m → m A = B ∨ m A = C ∨ m B = C → Perp m (vertical 0)) ∧
    ∀ Z ∈ ({A, B, C} : Set ℍ),
      Metric.infDist Z (axis (vertical 0)) = Real.arsinh 1 := by
  have hA' : (A : ℂ) = (1 : ℝ) + (1 : ℝ) * I := by rw [hA]; simp
  have hB' : (B : ℂ) = (2 : ℝ) + (2 : ℝ) * I := by rw [hB]; simp
  have hC' : (C : ℂ) = (3 : ℝ) + (3 : ℝ) * I := by rw [hC]; simp
  obtain ⟨h1, p1⟩ := diagonal one_pos two_pos (by norm_num) hA' hB'
  obtain ⟨h2, p2⟩ := diagonal one_pos three_pos (by norm_num) hA' hC'
  obtain ⟨h3, p3⟩ := diagonal two_pos three_pos (by norm_num) hB' hC'
  norm_num at h1 h2 h3
  refine ⟨fun z => ⟨h1 z, h2 z, h3 z⟩, ?_, ?_, ?_⟩
  · rintro ⟨O, h4, h5⟩
    have := ((h1 O).mp h4).symm.trans ((h2 O).mp h5)
    norm_num at this
  · rintro m hm (h | h | h)
    · exact p1 m hm h
    · exact p2 m hm h
    · exact p3 m hm h
  · have hax : axis (vertical 0) = {w : ℍ | w.re = 0} := Set.ext vertical_zero
    have key : ∀ {Z : ℍ} {t : ℝ}, 0 < t → (Z : ℂ) = t + t * I →
        Metric.infDist Z (axis (vertical 0)) = Real.arsinh 1 := by
      intro Z t ht hZ
      have Z1 : Z.re = t := by simpa using congrArg re hZ
      have Z2 : Z.im = t := by simpa using congrArg im hZ
      rw [hax, axis_distance, Z1, Z2, abs_of_pos ht, div_self ht.ne']
    rintro Z (rfl | rfl | rfl)
    · exact key one_pos hA'
    · exact key two_pos hB'
    · exact key three_pos hC'

/-- **A triangle without an orthocentre** (§3.B and §6): `A = 3i`,
`B = -3 + i`, `C = 3 + i` in the half-plane. Its altitudes are the imaginary
axis and the half-circles `|z + 3| = 1` and `|z - 3| = 1`; they do not meet,
and all three are perpendicular to the half-circle `|z|² = 8`. (By
`orthocentre` the triangle has an obtuse angle, the one at `A`.) -/
theorem no_orthocentre_example {A B C : ℍ} (hA : (A : ℂ) = 3 * I)
    (hB : (B : ℂ) = -3 + I) (hC : (C : ℂ) = 3 + I) {a b c p q r : ℍ → ℍ}
    (ha : IsMirror a) (hb : IsMirror b) (hc : IsMirror c) (hp : IsMirror p)
    (hq : IsMirror q) (hr : IsMirror r) (iA : b A = A ∧ c A = A)
    (iB : c B = B ∧ a B = B) (iC : a C = C ∧ b C = C)
    (pA : p A = A ∧ Perp p a) (qB : q B = B ∧ Perp q b)
    (rC : r C = C ∧ Perp r c) :
    axis p = {z : ℍ | z.re = 0} ∧ axis q = {z : ℍ | ‖(z : ℂ) + 3‖ = 1} ∧
      axis r = {z : ℍ | ‖(z : ℂ) - 3‖ = 1} ∧
      ∃ s, IsMirror s ∧ axis s = {z : ℍ | ‖(z : ℂ)‖ ^ 2 = 8} ∧
        Perp p s ∧ Perp q s ∧ Perp r s := by
  have A1 : A.re = 0 := by simpa using congrArg re hA
  have A2 : A.im = 3 := by simpa using congrArg im hA
  have B1 : B.re = -3 := by simpa using congrArg re hB
  have B2 : B.im = 1 := by simpa using congrArg im hB
  have C1 : C.re = 3 := by simpa using congrArg re hC
  have C2 : C.im = 1 := by simpa using congrArg im hC
  obtain ⟨α, hα⟩ := normal_exists ha
  obtain ⟨β, hβ⟩ := normal_exists hb
  obtain ⟨γ, hγ⟩ := normal_exists hc
  obtain ⟨π, hπ⟩ := normal_exists hp
  obtain ⟨κ, hκ⟩ := normal_exists hq
  obtain ⟨ρ, hρ⟩ := normal_exists hr
  have o1 := (halfNormals.perp_zero hπ hα).mp pA.2
  have o2 := (halfNormals.perp_zero hκ hβ).mp qB.2
  have o3 := (halfNormals.perp_zero hρ hγ).mp rC.2
  have hB : ∀ x y : Fin 3 → ℝ, halfNormals.B x y =
    x 0 * y 0 + (x 1 * y 2 + x 2 * y 1) / 2 := halfForm_apply
  rw [hB] at o1 o2 o3
  obtain ⟨uα, rfl⟩ := id hα
  obtain ⟨uβ, rfl⟩ := id hβ
  obtain ⟨uγ, rfl⟩ := id hγ
  obtain ⟨uπ, rfl⟩ := id hπ
  obtain ⟨uκ, rfl⟩ := id hκ
  obtain ⟨uρ, rfl⟩ := id hρ
  have a1 := (gl_fixed uα B).mp iB.2
  have a2 := (gl_fixed uα C).mp iC.1
  have b1 := (gl_fixed uβ A).mp iA.1
  have b2 := (gl_fixed uβ C).mp iC.2
  have c1 := (gl_fixed uγ A).mp iA.2
  have c2 := (gl_fixed uγ B).mp iB.1
  have p1 := (gl_fixed uπ A).mp pA.1
  have q1 := (gl_fixed uκ B).mp qB.1
  have r1 := (gl_fixed uρ C).mp rC.1
  rw [B1, B2] at a1 c2 q1
  rw [C1, C2] at a2 b2 r1
  rw [A1, A2] at b1 c1 p1
  -- the normals of the sides
  have α0 : α 0 = 0 := by linarith
  have α1 : α 1 = 10 * α 2 := by linarith
  have β0 : β 0 = β 2 / 6 := by linarith
  have β1 : β 1 = 9 * β 2 := by linarith
  have γ0 : γ 0 = -(γ 2 / 6) := by linarith
  have γ1 : γ 1 = 9 * γ 2 := by linarith
  have α2 : α 2 ≠ 0 := fun h => by rw [α0, α1, h] at uα; norm_num at uα
  have β2 : β 2 ≠ 0 := fun h => by rw [β0, β1, h] at uβ; norm_num at uβ
  have γ2 : γ 2 ≠ 0 := fun h => by rw [γ0, γ1, h] at uγ; norm_num at uγ
  -- the normals of the altitudes
  rw [α0, α1] at o1
  rw [β0, β1] at o2
  rw [γ0, γ1] at o3
  have o1' : π 1 + 10 * π 2 = 0 :=
    (mul_eq_zero.mp (show α 2 * (π 1 + 10 * π 2) = 0 by
      linear_combination 2 * o1)).resolve_left α2
  have o2' : κ 0 / 3 + κ 1 + 9 * κ 2 = 0 :=
    (mul_eq_zero.mp (show β 2 * (κ 0 / 3 + κ 1 + 9 * κ 2) = 0 by
      linear_combination 2 * o2)).resolve_left β2
  have o3' : -(ρ 0 / 3) + ρ 1 + 9 * ρ 2 = 0 :=
    (mul_eq_zero.mp (show γ 2 * (-(ρ 0 / 3) + ρ 1 + 9 * ρ 2) = 0 by
      linear_combination 2 * o3)).resolve_left γ2
  have π2 : π 2 = 0 := by linarith
  have π1 : π 1 = 0 := by linarith
  have π0 : π 0 ≠ 0 := fun h => by rw [h, π1] at uπ; norm_num at uπ
  have κ0 : κ 0 = -3 * κ 2 := by linarith
  have κ1 : κ 1 = -8 * κ 2 := by linarith
  have κ2 : κ 2 ≠ 0 := fun h => by rw [κ0, κ1, h] at uκ; norm_num at uκ
  have ρ0 : ρ 0 = 3 * ρ 2 := by linarith
  have ρ1 : ρ 1 = -8 * ρ 2 := by linarith
  have ρ2 : ρ 2 ≠ 0 := fun h => by rw [ρ0, ρ1, h] at uρ; norm_num at uρ
  have circle : ∀ (z : ℍ) (c : ℝ), ‖(z : ℂ) + c‖ = 1 ↔
      (z.re + c) ^ 2 + z.im ^ 2 = 1 := fun z c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      normSq_apply]
    simp
    rw [← sq, ← sq]
  -- the common perpendicular
  have h8 : (√8 : ℝ) ≠ 0 := by positivity
  have uσ : (![0, √8, (√8)⁻¹] : Fin 3 → ℝ) 0 ^ 2 +
      (![0, √8, (√8)⁻¹] : Fin 3 → ℝ) 1 *
        (![0, √8, (√8)⁻¹] : Fin 3 → ℝ) 2 = 1 := by
    simp [h8]
  have hσ : HalfNormal ![0, √8, (√8)⁻¹] (fun z => gl _ uσ • z) := ⟨uσ, rfl⟩
  have h88 : √8 * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, _, normal_mirror hσ, ?_, ?_, ?_, ?_⟩
  · ext z
    change gl π uπ • z = z ↔ z.re = 0
    rw [gl_fixed, π2, π1]
    constructor
    · intro h
      exact (mul_eq_zero.mp (show π 0 * z.re = 0 by linarith)).resolve_left π0
    · intro h; rw [h]; ring
  · ext z
    change gl κ uκ • z = z ↔ ‖(z : ℂ) + 3‖ = 1
    rw [gl_fixed, κ0, κ1, show (3 : ℂ) = ((3 : ℝ) : ℂ) by simp, circle]
    constructor
    · intro h
      refine mul_left_cancel₀ κ2 ?_
      linear_combination h
    · intro h
      linear_combination κ 2 * h
  · ext z
    change gl ρ uρ • z = z ↔ ‖(z : ℂ) - 3‖ = 1
    rw [gl_fixed, ρ0, ρ1, show (z : ℂ) - 3 = z + ((-3 : ℝ) : ℂ) by
      push_cast; ring, circle]
    constructor
    · intro h
      refine mul_left_cancel₀ ρ2 ?_
      linear_combination h
    · intro h
      linear_combination ρ 2 * h
  · ext z
    change gl _ uσ • z = z ↔ ‖(z : ℂ)‖ ^ 2 = 8
    rw [gl_fixed, Complex.sq_norm, normSq_apply]
    simp only [Matrix.cons_val]
    change _ ↔ z.re * z.re + z.im * z.im = 8
    constructor
    · intro h
      field_simp at h
      linear_combination h + h88
    · intro h
      field_simp
      linear_combination h - h88
  · rw [halfNormals.perp_zero hπ hσ, hB, π1, π2]
    simp
  · rw [halfNormals.perp_zero hκ hσ, hB, κ1]
    simp only [Matrix.cons_val]
    field_simp
    linear_combination κ 2 * h88
  · rw [halfNormals.perp_zero hρ hσ, hB, ρ1]
    simp only [Matrix.cons_val]
    field_simp
    linear_combination ρ 2 * h88

/-! ## Euclid's space of every dimension -/

section Space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped RealInnerProductSpace

/-- **The mirror in the hyperplane** through `p` with the unit normal `u`
(§2): the map `x ↦ x - 2 ⟨u, x - p⟩ u`. In space it is the plane reflection,
on a line the reflection in the point `p`. -/
def planeMirror (u p x : V) : V := x - (2 * ⟪u, x - p⟫) • u

/-- **Plane mirrors undo themselves** (§2; Lučić, Theorem 15.2), in Euclid's
space of every dimension: the mirror is an isometry, it is its own inverse,
and it keeps exactly the points of its hyperplane `⟨u, x - p⟩ = 0`. -/
theorem plane_mirror {u : V} (hu : ‖u‖ = 1) (p : V) :
    Isometry (planeMirror u p) ∧
    (∀ x, planeMirror u p (planeMirror u p x) = x) ∧
      ∀ x, planeMirror u p x = x ↔ ⟪u, x - p⟫ = 0 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have u0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  refine ⟨Isometry.of_dist_eq fun x y => ?_, fun x => ?_, fun x => ?_⟩
  · have e : planeMirror u p x - planeMirror u p y =
        (x - y) - (2 * ⟪u, x - y⟫) • u := by
      have : ⟪u, x - y⟫ = ⟪u, x - p⟫ - ⟪u, y - p⟫ := by
        rw [← inner_sub_right, sub_sub_sub_cancel_right]
      rw [planeMirror, planeMirror, this]
      module
    rw [dist_eq_norm, dist_eq_norm, e, ← sq_eq_sq₀ (norm_nonneg _)
      (norm_nonneg _), norm_sub_sq_real, norm_smul, hu, inner_smul_right,
      real_inner_comm, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  · have : planeMirror u p x - p = (x - p) - (2 * ⟪u, x - p⟫) • u := by
      rw [planeMirror]; abel
    rw [planeMirror, this, inner_sub_right, inner_smul_right, huu,
      planeMirror]
    module
  · rw [planeMirror, sub_eq_self, smul_eq_zero, or_iff_left u0,
      mul_eq_zero, or_iff_right two_ne_zero]

/-- An isometry of the space that keeps the origin, as a product of mirrors
through the origin. -/
private theorem linear_mirrors [FiniteDimensional ℝ V] {f : V → V}
    (hf : Isometry f) (h0 : f 0 = 0) :
    ∃ l : List (V × V), l.length ≤ Module.finrank ℝ V ∧
      (∀ v ∈ l, ‖v.1‖ = 1) ∧
        f = product (l.map fun v => planeMirror v.1 v.2) := by
  let A := hf.affineIsometryOfStrictConvexSpace
  have hA : ∀ z, f z = A.linearIsometry z := by
    intro z
    have := A.map_vadd 0 z
    simpa [A, h0] using this
  let φ := A.linearIsometry.toLinearIsometryEquiv rfl
  obtain ⟨l, hl, e⟩ := φ.reflections_generate_dim
  -- drop the zero vectors, normalize the others
  have key : ∀ l : List V, ∃ l' : List (V × V), l'.length ≤ l.length ∧
      (∀ v ∈ l', ‖v.1‖ = 1) ∧
        ⇑(l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod =
          product (l'.map fun v => planeMirror v.1 v.2) := by
    intro l
    induction l with
    | nil => exact ⟨[], le_rfl, by simp, rfl⟩
    | cons v l ih =>
      obtain ⟨l', h1, h2, h3⟩ := ih
      have hv : ∀ x, (ℝ ∙ v)ᗮ.reflection x =
          x - (2 * (⟪v, x⟫ / ‖v‖ ^ 2)) • v := fun x => by
        rw [Submodule.reflection_orthogonal_apply,
          Submodule.reflection_singleton_apply]
        simp only [RCLike.ofReal_real_eq_id, id]
        module
      by_cases v0 : v = 0
      · refine ⟨l', h1.trans (by simp), h2, ?_⟩
        rw [← h3, List.map_cons, List.prod_cons]
        ext x
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hv, v0,
          smul_zero, sub_zero]
      · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
        refine ⟨(‖v‖⁻¹ • v, 0) :: l', by simpa using h1, ?_, ?_⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          refine ⟨?_, h2⟩
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
        · rw [List.map_cons, List.prod_cons, List.map_cons]
          ext x
          rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hv, h3]
          change _ = planeMirror (‖v‖⁻¹ • v) 0 (product _ x)
          rw [planeMirror, sub_zero, inner_smul_left, smul_smul]
          congr 2
          simp only [conj_trivial]
          field_simp
  obtain ⟨l', h1, h2, h3⟩ := key l
  refine ⟨l', h1.trans hl, h2, ?_⟩
  rw [← h3, ← e]
  exact funext hA

/-- **At most `n + 1` mirrors** (§2; Lučić, Theorems 15.9–15.11 for
`n = 1, 2, 3`; the theorem of Cartan and Dieudonné), in Euclid's space of
every dimension `n`: each isometry is a product of at most `n + 1` mirrors in
hyperplanes. -/
theorem space_mirrors [FiniteDimensional ℝ V] {f : V → V} (hf : Isometry f) :
    ∃ l : List (V × V), l.length ≤ Module.finrank ℝ V + 1 ∧
      (∀ v ∈ l, ‖v.1‖ = 1) ∧
        f = product (l.map fun v => planeMirror v.1 v.2) := by
  by_cases h0 : f 0 = 0
  · obtain ⟨l, h1, h2⟩ := linear_mirrors hf h0
    exact ⟨l, h1.trans (Nat.le_succ _), h2⟩
  · -- one mirror brings the image of the origin back
    have n0 : ‖f 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    set u := ‖f 0‖⁻¹ • f 0 with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    obtain ⟨m1, m2, -⟩ := plane_mirror hu1 ((2 : ℝ)⁻¹ • f 0)
    obtain ⟨l, h1, h2, h3⟩ := linear_mirrors (m1.comp hf) (by
      rw [Function.comp_apply, planeMirror, hu, inner_smul_left,
        show f 0 - (2 : ℝ)⁻¹ • f 0 = (2 : ℝ)⁻¹ • f 0 by module,
        inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
      simp only [conj_trivial]
      rw [show 2 * (‖f 0‖⁻¹ * ((2 : ℝ)⁻¹ * ‖f 0‖ ^ 2)) * ‖f 0‖⁻¹ = 1 by
        field_simp, one_smul, sub_self])
    refine ⟨(u, (2 : ℝ)⁻¹ • f 0) :: l, by simpa using h1, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hu1, h2⟩
    · rw [List.map_cons]
      change f = planeMirror _ _ ∘ product _
      rw [← h3]
      exact funext fun x => (m2 _).symm

end Space

end Mirrors
