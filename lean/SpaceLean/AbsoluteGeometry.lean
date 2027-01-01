import SpaceLean.Mirrors

/-!
# Absolute geometry: continuity, Legendre's theorems and the parallel axiom

The chapters "Continuity" (§21–25) and "Euclidean geometry" (§26–29) of Z. Lučić, *Euklidska i
hiperbolička geometrija*. An *absolute plane* is here, as in `Mirrors.lean`, a metric space similar
to Euclid's plane `ℂ` or to the hyperbolic plane `ℍ`, with its lines given by their mirrors. That
the axioms of absolute geometry with continuity have no other planes is a classical theorem, which
is not proved here; so a statement "in every absolute plane" is proved in the two planes and
carried along a similarity.

* **The parallel axiom** (`disguises`): in an absolute plane the following are equivalent: the
  plane is Euclid's; axiom VE; Playfair's axiom; the perpendiculars of one arm of an angle meet the
  other arm; there is a rectangle; every equidistant curve is a line; three points that are not on
  one line lie on a circle; there is a similarity that is not an isometry. In the hyperbolic plane
  each of them fails, and the common perpendicular of two lines is their one shortest way
  (`shortest`). The two planes are not similar (`two_planes`), and the hyperbolic plane has its own
  unit of length (`half_rigid`).
* **Continuity** (§21–22): multiples and halves of a segment, Cantor's sequences, Dedekind's
  theorem and its equivalence with the least upper bound in every ordered field (`dedekind_iff`),
  the boundary ray of §25 cut out by Dedekind's theorem (`boundary_ray`), the uniqueness of the
  measure of segments (`measure_unique`) and the binary digits of a length (`halving`).
* **Legendre's theorems and the regular solids** (§23–24), the arithmetic: the chain that
  Archimedes' axiom breaks, the defect that adds, the faces that fit around a vertex
  (`around_vertex`).
* **The theorem of Bravais** (§24): a group of motions of an absolute plane, or of Euclid's space
  of any dimension, with a finite orbit keeps a point, the centre of the smallest ball around the
  orbit (`bravais`, `bravais_flat`).
* **The angle of parallelism** in the half-plane: `cos Π(d) = tanh d` (`half_parallels`).
* **Similarity and inversion** (§27–29): Pythagoras' theorem by the altitude, the power of a point,
  the images of lines and circles under inversion, the number of two circles that inversion keeps
  and its logarithm for concentric circles, Heron's formula, and the two circles of Euclid's first
  construction, which have no common rational point.

Legendre's theorems themselves (the sum of the angles of a triangle is at most `π`, and one
triangle with the sum `π` gives all) are not derived from the axioms here: the sum is `π` in
Euclid's plane (Mathlib's `EuclideanGeometry.angle_add_angle_add_angle_eq_pi`) and less than `π` in
the hyperbolic plane (`HypTriangle.Tri.defect_pos` in `HyperbolicTriangle.lean`).

Used by the lesson `ehg_continuity_legendre_parallel.html`.
-/

open Set Mirrors UpperHalfPlane

namespace Absolute

/-! ## 1. The parallel axiom in seven disguises -/

section Statements

variable (X : Type*) [MetricSpace X]

/-- **Axiom VE** (p. 204): there are a line `a` and a point `B` off it such that at most one line
through `B` misses `a`. -/
def AxiomVE : Prop := ∃ (a : X → X) (B : X), IsMirror a ∧ a B ≠ B ∧
  ∀ b c, IsMirror b → IsMirror c → b B = B → c B = B → (∀ Z, a Z = Z → b Z ≠ Z) →
    (∀ Z, a Z = Z → c Z ≠ Z) → b = c

/-- **Playfair's axiom** for every line `a` and every point `B` off it: exactly one line through `B`
misses `a`. -/
def Playfair : Prop := ∀ (a : X → X) (B : X), IsMirror a → a B ≠ B →
  ∃! b, IsMirror b ∧ b B = B ∧ ∀ Z, a Z = Z → b Z ≠ Z

/-- **Perpendiculars meet the other arm** (5°): if `a` and `b` meet and are not perpendicular, every
perpendicular `p` of `a` meets `b`. -/
def PerpMeets : Prop := ∀ a b p : X → X, IsMirror a → IsMirror b → IsMirror p →
  (∃ O, a O = O ∧ b O = O) → ¬Perp a b → Perp a p → ∃ Z, b Z = Z ∧ p Z = Z

/-- **There is a rectangle** (4°): four lines, each perpendicular to the next one. -/
def Rectangle : Prop := ∃ a b c d : X → X, IsMirror a ∧ IsMirror b ∧ IsMirror c ∧ IsMirror d ∧
  a ≠ c ∧ b ≠ d ∧ Perp a b ∧ Perp b c ∧ Perp c d ∧ Perp d a

/-- **Every equidistant curve is a line** (8°): for a line `a` and a point `B` off it some line
through `B` consists of points that are as far from `a` as `B` is. The distance from `Z` to its
image in the mirror `a` is twice the distance from `a`. -/
def Equidistant : Prop := ∀ (a : X → X) (B : X), IsMirror a → a B ≠ B →
  ∃ b, IsMirror b ∧ b B = B ∧ ∀ Z, b Z = Z → dist Z (a Z) = dist B (a B)

/-- **Through any three points that are not on one line passes a circle** (10°). -/
def Circumcircle : Prop := ∀ A B C : X, Triangle A B C →
  ∃ O, dist O A = dist O B ∧ dist O B = dist O C

/-- **Similar figures of different size** (Wallis): a similarity whose coefficient is not `1`. -/
def Similar : Prop := ∃ (f : X ≃ X) (k : ℝ), 0 < k ∧ k ≠ 1 ∧ ∀ P Q, dist (f P) (f Q) = k * dist P Q

end Statements

section Transport

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A mirror of `X` seen in a plane `Y` similar to `X`. -/
def seen (e : X ≃ᵈ Y) (m : X → X) : Y → Y := fun y => e (m (e.symm y))

theorem seen_apply (e : X ≃ᵈ Y) (m : X → X) (x : X) : seen e m (e x) = e (m x) := by
  simp [seen]

theorem seen_back (e : X ≃ᵈ Y) (m : X → X) : seen e.symm (seen e m) = m := by
  funext x
  simp [seen]

theorem seen_forth (e : X ≃ᵈ Y) (m : Y → Y) : seen e (seen e.symm m) = m := by
  funext x
  simp [seen]

theorem seen_fix (e : X ≃ᵈ Y) (m : X → X) (x : X) : seen e m (e x) = e x ↔ m x = x := by
  rw [seen_apply]
  exact e.injective.eq_iff

theorem seen_fix' (e : X ≃ᵈ Y) (m : X → X) (y : Y) : seen e m y = y ↔ m (e.symm y) = e.symm y := by
  rw [← seen_fix e m, e.apply_symm_apply]

theorem seen_mirror (e : X ≃ᵈ Y) {m : X → X} (hm : IsMirror m) : IsMirror (seen e m) := by
  obtain ⟨hi, ⟨z, hz⟩, p, q, hpq, hp, hq⟩ := hm
  refine ⟨Isometry.of_dist_eq fun x y => ?_, ⟨e z, fun h => hz ((seen_fix e m z).mp h)⟩, e p, e q,
    fun h => hpq (e.injective h), (seen_fix e m p).mpr hp, (seen_fix e m q).mpr hq⟩
  simp only [seen]
  rw [Dilation.dist_eq e, hi.dist_eq, ← Dilation.dist_eq e, e.apply_symm_apply, e.apply_symm_apply]

theorem seen_inj (e : X ≃ᵈ Y) {m n : X → X} (h : seen e m = seen e n) : m = n := by
  rw [← seen_back e m, h, seen_back]

theorem seen_perp (e : X ≃ᵈ Y) {m n : X → X} (h : Perp m n) : Perp (seen e m) (seen e n) := by
  refine ⟨fun k => h.1 (seen_inj e k), funext fun y => ?_⟩
  have := congrFun h.2 (e.symm y)
  simp only [Function.comp_apply] at this
  simp [seen, this]

theorem AxiomVE.seen (e : X ≃ᵈ Y) (h : AxiomVE X) : AxiomVE Y := by
  obtain ⟨a, B, ha, hB, h⟩ := h
  refine ⟨Absolute.seen e a, e B, seen_mirror e ha, fun k => hB ((seen_fix e a B).mp k), ?_⟩
  intro b c hb hc bB cB h1 h2
  have k : ∀ {m : Y → Y}, m (e B) = e B → Absolute.seen e.symm m B = B := fun {m} hm => by
    rw [seen_fix']
    simpa using hm
  have k2 : ∀ {m : Y → Y}, (∀ Z, Absolute.seen e a Z = Z → m Z ≠ Z) →
      ∀ Z, a Z = Z → Absolute.seen e.symm m Z ≠ Z := fun {m} hm Z hZ hh => by
    rw [seen_fix'] at hh
    exact hm (e Z) ((seen_fix e a Z).mpr hZ) (by simpa using hh)
  have := h _ _ (seen_mirror e.symm hb) (seen_mirror e.symm hc) (k bB) (k cB) (k2 h1) (k2 h2)
  exact seen_inj e.symm this

theorem Playfair.seen (e : X ≃ᵈ Y) (h : Playfair X) : Playfair Y := by
  intro a B ha hB
  obtain ⟨b, ⟨hb, bB, hb2⟩, hu⟩ := h (Absolute.seen e.symm a) (e.symm B) (seen_mirror e.symm ha)
    (fun k => hB ((seen_fix e.symm a B).mp k))
  refine ⟨Absolute.seen e b, ⟨seen_mirror e hb, (seen_fix' e b B).mpr bB, fun Z hZ hh => ?_⟩, ?_⟩
  · exact hb2 (e.symm Z) ((seen_fix e.symm a Z).mpr hZ) ((seen_fix' e b Z).mp hh)
  · rintro c ⟨hc, cB, hc2⟩
    have := hu (Absolute.seen e.symm c) ⟨seen_mirror e.symm hc, (seen_fix e.symm c B).mpr cB,
      fun Z hZ hh => ?_⟩
    · rw [← this, seen_forth]
    · rw [seen_fix'] at hZ hh
      exact hc2 _ hZ hh

theorem PerpMeets.seen (e : X ≃ᵈ Y) (h : PerpMeets X) : PerpMeets Y := by
  rintro a b p ha hb hp ⟨O, aO, bO⟩ hab hap
  obtain ⟨Z, bZ, pZ⟩ := h _ _ _ (seen_mirror e.symm ha) (seen_mirror e.symm hb)
    (seen_mirror e.symm hp) ⟨e.symm O, (seen_fix e.symm a O).mpr aO, (seen_fix e.symm b O).mpr bO⟩
    (fun k => hab (by simpa only [seen_forth] using seen_perp e k)) (seen_perp e.symm hap)
  rw [seen_fix'] at bZ pZ
  exact ⟨_, bZ, pZ⟩

theorem Rectangle.seen (e : X ≃ᵈ Y) (h : Rectangle X) : Rectangle Y := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hac, hbd, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, _, seen_mirror e ha, seen_mirror e hb, seen_mirror e hc, seen_mirror e hd,
    fun k => hac (seen_inj e k), fun k => hbd (seen_inj e k), seen_perp e h1, seen_perp e h2,
    seen_perp e h3, seen_perp e h4⟩

theorem Circumcircle.seen (e : X ≃ᵈ Y) (h : Circumcircle X) : Circumcircle Y := by
  intro A B C tri
  obtain ⟨O, h1, h2⟩ := h (e.symm A) (e.symm B) (e.symm C) fun ⟨s, hs, sA, sB, sC⟩ =>
    tri ⟨Absolute.seen e s, seen_mirror e hs, (seen_fix' e s A).mpr sA, (seen_fix' e s B).mpr sB,
      (seen_fix' e s C).mpr sC⟩
  have k : ∀ Z, dist (e O) Z = Dilation.ratio e * dist O (e.symm Z) := fun Z => by
    rw [← Dilation.dist_eq e, e.apply_symm_apply]
  exact ⟨e O, by rw [k, k, h1], by rw [k, k, h2]⟩

theorem Equidistant.seen (e : X ≃ᵈ Y) (h : Equidistant X) : Equidistant Y := by
  intro a B ha hB
  obtain ⟨b, hb, bB, hk⟩ := h (Absolute.seen e.symm a) (e.symm B) (seen_mirror e.symm ha)
    (fun k => hB ((seen_fix e.symm a B).mp k))
  refine ⟨Absolute.seen e b, seen_mirror e hb, (seen_fix' e b B).mpr bB, fun Z hZ => ?_⟩
  have := hk _ ((seen_fix' e b Z).mp hZ)
  rw [seen_apply, seen_apply, Dilation.dist_eq e.symm, Dilation.dist_eq e.symm] at this
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero e.symm)) this

theorem Similar.seen (e : X ≃ᵈ Y) (h : Similar X) : Similar Y := by
  obtain ⟨f, k, hk, hk1, hf⟩ := h
  refine ⟨(e.symm.toEquiv.trans f).trans e.toEquiv, k, hk, hk1, fun P Q => ?_⟩
  change dist (e (f (e.symm P))) (e (f (e.symm Q))) = _
  rw [Dilation.dist_eq e, hf, ← mul_assoc, mul_comm _ k, mul_assoc, ← Dilation.dist_eq e,
    e.apply_symm_apply, e.apply_symm_apply]

end Transport

/-! ### In Euclid's plane all of them hold -/

theorem line_re (a : Fin 3 → ℝ) (z : ℂ) :
    (lineMirror a z).re = z.re - 2 * (a 0 * z.re + a 1 * z.im - a 2) * a 0 := by
  simp [lineMirror]

theorem line_im (a : Fin 3 → ℝ) (z : ℂ) :
    (lineMirror a z).im = z.im - 2 * (a 0 * z.re + a 1 * z.im - a 2) * a 1 := by
  simp [lineMirror]

theorem fix_line {a : Fin 3 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (z : ℂ) :
    lineMirror a z = z ↔ a 0 * z.re + a 1 * z.im = a 2 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    rw [line_re] at h1
    rw [line_im] at h2
    linear_combination (-a 0 / 2) * h1 - (a 1 / 2) * h2 -
      (a 0 * z.re + a 1 * z.im - a 2) * ha
  · intro h
    apply Complex.ext
    · rw [line_re, h]
      ring
    · rw [line_im, h]
      ring

/-- Two lines of Euclid's plane are perpendicular when their normals are. -/
theorem perp_line {a b : Fin 3 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) :
    Perp (lineMirror a) (lineMirror b) ↔ a 0 * b 0 + a 1 * b 1 = 0 := by
  constructor
  · rintro ⟨h, hc⟩
    by_contra hs
    refine h (funext fun z => ?_)
    -- the commutator is `4 ⟨a, b⟩ (ℓ_b ν_a - ℓ_a ν_b)`
    have key : ∀ w : ℂ,
        (b 0 * w.re + b 1 * w.im - b 2) * a 0 = (a 0 * w.re + a 1 * w.im - a 2) * b 0 ∧
        (b 0 * w.re + b 1 * w.im - b 2) * a 1 = (a 0 * w.re + a 1 * w.im - a 2) * b 1 := by
      intro w
      have h0 := congrFun hc w
      simp only [Function.comp_apply] at h0
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp only [line_re, line_im] at h1 h2
      constructor
      · refine mul_left_cancel₀ hs ?_
        linear_combination h1 / 4
      · refine mul_left_cancel₀ hs ?_
        linear_combination h2 / 4
    obtain ⟨k1, k2⟩ := key z
    have F : (b 0 * z.re + b 1 * z.im - b 2) * (a 0 * b 0 + a 1 * b 1) =
        a 0 * z.re + a 1 * z.im - a 2 := by
      linear_combination b 0 * k1 + b 1 * k2 + (a 0 * z.re + a 1 * z.im - a 2) * hb
    have G : (a 0 * z.re + a 1 * z.im - a 2) * (a 0 * b 0 + a 1 * b 1) =
        b 0 * z.re + b 1 * z.im - b 2 := by
      linear_combination -a 0 * k1 - a 1 * k2 + (b 0 * z.re + b 1 * z.im - b 2) * ha
    apply Complex.ext
    · rw [line_re, line_re]
      linear_combination 2 * (-b 0 * G - (a 0 * b 0 + a 1 * b 1) * k1 + a 0 * F)
    · rw [line_im, line_im]
      linear_combination 2 * (-b 1 * G - (a 0 * b 0 + a 1 * b 1) * k2 + a 1 * F)
  · intro hs
    refine ⟨fun h => ?_, funext fun z => ?_⟩
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h Complex.I
      have a1 := congrArg Complex.re h0
      have a2 := congrArg Complex.im h0
      have b1 := congrArg Complex.re h1
      have b2 := congrArg Complex.im h1
      have c1 := congrArg Complex.re h2
      have c2 := congrArg Complex.im h2
      simp only [line_re, line_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im] at a1 a2 b1 b2 c1 c2
      have e1 : a 0 ^ 2 = b 0 ^ 2 := by linear_combination (a1 - b1) / 2
      have e2 : a 0 * a 1 = b 0 * b 1 := by linear_combination (a2 - b2) / 2
      have e3 : a 1 ^ 2 = b 1 ^ 2 := by linear_combination (a2 - c2) / 2
      have : (a 0 * b 0 + a 1 * b 1) ^ 2 = 1 := by
        linear_combination (-(a 0 ^ 2)) * e1 - (a 1 ^ 2) * e3 - 2 * a 0 * a 1 * e2 +
          (a 0 ^ 2 + a 1 ^ 2 + 1) * ha
      rw [hs] at this
      norm_num at this
    · simp only [Function.comp_apply]
      apply Complex.ext
      · simp only [line_re, line_im]
        linear_combination 4 * ((b 0 * z.re + b 1 * z.im - b 2) * a 0 -
          (a 0 * z.re + a 1 * z.im - a 2) * b 0) * hs
      · simp only [line_re, line_im]
        linear_combination 4 * ((b 0 * z.re + b 1 * z.im - b 2) * a 1 -
          (a 0 * z.re + a 1 * z.im - a 2) * b 1) * hs

/-- Two lines of Euclid's plane that are not parallel meet. -/
theorem lines_meet {a b : Fin 3 → ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1)
    (hD : a 0 * b 1 - a 1 * b 0 ≠ 0) : ∃ Z, lineMirror a Z = Z ∧ lineMirror b Z = Z := by
  refine ⟨⟨(a 2 * b 1 - a 1 * b 2) / (a 0 * b 1 - a 1 * b 0),
    (a 0 * b 2 - a 2 * b 0) / (a 0 * b 1 - a 1 * b 0)⟩, ?_, ?_⟩
  · rw [fix_line ha]
    change a 0 * (_ / _) + a 1 * (_ / _) = a 2
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]
    ring
  · rw [fix_line hb]
    change b 0 * (_ / _) + b 1 * (_ / _) = b 2
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]
    ring

theorem euclid_playfair : Playfair ℂ := by
  intro m B hm hB
  obtain ⟨a, ha, rfl⟩ := euclid_line_iff.mp hm
  set b : Fin 3 → ℝ := ![a 0, a 1, a 0 * B.re + a 1 * B.im] with hbdef
  have b0 : b 0 = a 0 := rfl
  have b1 : b 1 = a 1 := rfl
  have b2 : b 2 = a 0 * B.re + a 1 * B.im := rfl
  have hb : b 0 ^ 2 + b 1 ^ 2 = 1 := by rw [b0, b1, ha]
  refine ⟨lineMirror b, ⟨euclid_line_iff.mpr ⟨b, hb, rfl⟩, ?_, fun Z hZ hh => ?_⟩, ?_⟩
  · rw [fix_line hb, b0, b1, b2]
  · rw [fix_line ha] at hZ
    rw [fix_line hb, b0, b1, b2, hZ] at hh
    exact hB ((fix_line ha B).mpr hh.symm)
  · rintro n ⟨hn, nB, hmiss⟩
    obtain ⟨c, hc, rfl⟩ := euclid_line_iff.mp hn
    have hD : a 0 * c 1 - a 1 * c 0 = 0 := by
      by_contra hD
      obtain ⟨Z, h1, h2⟩ := lines_meet ha hc hD
      exact hmiss Z h1 h2
    rw [fix_line hc] at nB
    set t := a 0 * c 0 + a 1 * c 1 with ht
    have c0 : c 0 = t * a 0 := by linear_combination -c 0 * ha - a 1 * hD
    have c1 : c 1 = t * a 1 := by linear_combination -c 1 * ha + a 0 * hD
    have c2 : c 2 = t * b 2 := by rw [← nB, c0, c1, b2]; ring
    have ht2 : t ^ 2 = 1 := by
      rw [c0, c1] at hc
      linear_combination hc - t ^ 2 * ha
    funext z
    apply Complex.ext
    · rw [line_re, line_re, b0, b1, c0, c1, c2]
      linear_combination -2 * (a 0 * z.re + a 1 * z.im - b 2) * a 0 * ht2
    · rw [line_im, line_im, b0, b1, c0, c1, c2]
      linear_combination -2 * (a 0 * z.re + a 1 * z.im - b 2) * a 1 * ht2

theorem euclid_equidistant : Equidistant ℂ := by
  intro m B hm hB
  obtain ⟨a, ha, rfl⟩ := euclid_line_iff.mp hm
  set b : Fin 3 → ℝ := ![a 0, a 1, a 0 * B.re + a 1 * B.im] with hbdef
  have b0 : b 0 = a 0 := rfl
  have b1 : b 1 = a 1 := rfl
  have b2 : b 2 = a 0 * B.re + a 1 * B.im := rfl
  have hb : b 0 ^ 2 + b 1 ^ 2 = 1 := by rw [b0, b1, ha]
  refine ⟨lineMirror b, euclid_line_iff.mpr ⟨b, hb, rfl⟩, ?_, fun Z hZ => ?_⟩
  · rw [fix_line hb, b0, b1, b2]
  · rw [fix_line hb, b0, b1, b2] at hZ
    have : Z - lineMirror a Z = B - lineMirror a B := by
      apply Complex.ext
      · rw [Complex.sub_re, Complex.sub_re, line_re, line_re, hZ]
        ring
      · rw [Complex.sub_im, Complex.sub_im, line_im, line_im, hZ]
        ring
    rw [dist_eq_norm, dist_eq_norm, this]

theorem euclid_perpMeets : PerpMeets ℂ := by
  rintro m n q hm hn hq - hmn hmq
  obtain ⟨a, ha, rfl⟩ := euclid_line_iff.mp hm
  obtain ⟨b, hb, rfl⟩ := euclid_line_iff.mp hn
  obtain ⟨p, hp, rfl⟩ := euclid_line_iff.mp hq
  rw [perp_line ha hb] at hmn
  rw [perp_line ha hp] at hmq
  refine lines_meet hb hp fun hD => hmn ?_
  have e : (a 0 * b 0 + a 1 * b 1) * 1 = 0 := by
    linear_combination (-(a 0 * b 0 + a 1 * b 1)) * hp + (b 0 * p 0 + b 1 * p 1) * hmq +
      (a 0 * p 1 - a 1 * p 0) * hD
  rwa [mul_one] at e

theorem euclid_rectangle : Rectangle ℂ := by
  have u1 : (![1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![1, 0, 0] : Fin 3 → ℝ) 1 ^ 2 = 1 := by simp
  have u2 : (![0, 1, 0] : Fin 3 → ℝ) 0 ^ 2 + (![0, 1, 0] : Fin 3 → ℝ) 1 ^ 2 = 1 := by simp
  have u3 : (![1, 0, 1] : Fin 3 → ℝ) 0 ^ 2 + (![1, 0, 1] : Fin 3 → ℝ) 1 ^ 2 = 1 := by simp
  have u4 : (![0, 1, 1] : Fin 3 → ℝ) 0 ^ 2 + (![0, 1, 1] : Fin 3 → ℝ) 1 ^ 2 = 1 := by simp
  refine ⟨lineMirror ![1, 0, 0], lineMirror ![0, 1, 0], lineMirror ![1, 0, 1],
    lineMirror ![0, 1, 1],
    euclid_line_iff.mpr ⟨_, u1, rfl⟩, euclid_line_iff.mpr ⟨_, u2, rfl⟩,
    euclid_line_iff.mpr ⟨_, u3, rfl⟩, euclid_line_iff.mpr ⟨_, u4, rfl⟩, fun h => ?_, fun h => ?_,
    (perp_line u1 u2).mpr (by simp), (perp_line u2 u3).mpr (by simp),
    (perp_line u3 u4).mpr (by simp),
    (perp_line u4 u1).mpr (by simp)⟩
  · have h1 : lineMirror ![1, 0, 0] 0 = 0 := (fix_line u1 0).mpr (by simp)
    rw [h, fix_line u3] at h1
    simp at h1
  · have h1 : lineMirror ![0, 1, 0] 0 = 0 := (fix_line u2 0).mpr (by simp)
    rw [h, fix_line u4] at h1
    simp at h1

theorem euclid_similar : Similar ℂ := by
  refine ⟨Equiv.mulLeft₀ (2 : ℂ) two_ne_zero, 2, two_pos, by norm_num, fun P Q => ?_⟩
  change dist (2 * P) (2 * Q) = 2 * dist P Q
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
  norm_num

theorem euclid_circumcircle : Circumcircle ℂ := by
  intro A B C tri
  have hD : (B.re - A.re) * (C.im - A.im) - (B.im - A.im) * (C.re - A.re) ≠ 0 := by
    intro hD
    apply tri
    by_cases hBA : A = B
    · by_cases hCA : A = C
      · obtain ⟨s, ⟨hs, h1, -⟩, -⟩ := one_mirror (X := ℂ) (A := A) (B := A + 1) (by simp)
        exact ⟨s, hs, h1, hBA ▸ h1, hCA ▸ h1⟩
      · obtain ⟨s, ⟨hs, h1, h2⟩, -⟩ := one_mirror (X := ℂ) hCA
        exact ⟨s, hs, h1, hBA ▸ h1, h2⟩
    · obtain ⟨s, ⟨hs, h1, h2⟩, -⟩ := one_mirror (X := ℂ) hBA
      refine ⟨s, hs, h1, h2, ?_⟩
      obtain ⟨n, hn, rfl⟩ := euclid_line_iff.mp hs
      rw [fix_line hn] at h1 h2 ⊢
      have hne : (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 ≠ 0 := by
        intro h0
        have k1 : B.re - A.re = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
        have k2 : B.im - A.im = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
        exact hBA (Complex.ext (by linarith) (by linarith))
      refine mul_left_cancel₀ hne ?_
      linear_combination
        ((B.re - A.re) * (C.re - A.re) + (B.im - A.im) * (C.im - A.im)) * (h2 - h1) +
        ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) * h1 +
          (n 1 * (B.re - A.re) - n 0 * (B.im - A.im)) * hD
  set u := B.re - A.re with hu
  set v := B.im - A.im with hv
  set p := C.re - A.re with hp
  set q := C.im - A.im with hq
  have e1 : B.re = A.re + u := by rw [hu]; ring
  have e2 : B.im = A.im + v := by rw [hv]; ring
  have e3 : C.re = A.re + p := by rw [hp]; ring
  have e4 : C.im = A.im + q := by rw [hq]; ring
  refine ⟨⟨A.re + ((u ^ 2 + v ^ 2) * q - (p ^ 2 + q ^ 2) * v) / (2 * (u * q - v * p)),
    A.im + ((p ^ 2 + q ^ 2) * u - (u ^ 2 + v ^ 2) * p) / (2 * (u * q - v * p))⟩, ?_, ?_⟩
  · rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, e1, e2]
    congr 1
    field_simp
    ring
  · rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, e1, e2, e3, e4]
    congr 1
    field_simp
    ring

/-! ### In the hyperbolic plane each of them fails -/

section General

variable {X : Type*} [MetricSpace X] [AbsolutePlane X]

/-- A mirror that exchanges two points of a line is perpendicular to the line. -/
theorem perp_of_swap {m n : X → X} (hm : IsMirror m) (hn : IsMirror n) {A B : X} (hAB : A ≠ B)
    (h : m A = B) (hA : n A = A) (hB : n B = B) : Perp m n := by
  have hm2 : ∀ z, m (m z) = z := mirror_mirror hm
  have h' : m B = A := by rw [← h, hm2]
  refine (perp_iff hm hn).mpr ⟨fun e => hAB (by rw [← h, e, hA]), ?_⟩
  rw [carries_iff hn hn hm]
  let J : X ≃ᵢ X := .mk' m m hm2 hm.1
  have h1 : IsMirror (m ∘ n ∘ m) := (moved_mirror hn J).1
  obtain ⟨k, -, hu⟩ := one_mirror hAB
  rw [hu _ ⟨h1, by simp [h, hB, h'], by simp [h', hA, h]⟩, hu n ⟨hn, hA, hB⟩]

end General

/-- The point `x + i y` of the half-plane. -/
def pt (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

@[simp] theorem pt_re (x y : ℝ) (hy : 0 < y) : (pt x y hy).re = x := rfl

@[simp] theorem pt_im (x y : ℝ) (hy : 0 < y) : (pt x y hy).im = y := rfl

theorem ext_pt {z w : ℍ} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w :=
  UpperHalfPlane.ext (Complex.ext h1 h2)

theorem cosh_dist' (z w : ℍ) : Real.cosh (dist z w) =
    1 + ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im) := by
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  rfl

theorem dist_le_iff {z w z' w' : ℍ} :
    dist z w ≤ dist z' w' ↔ Real.cosh (dist z w) ≤ Real.cosh (dist z' w') := by
  rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]

theorem dist_eq_iff {z w z' w' : ℍ} :
    dist z w = dist z' w' ↔ Real.cosh (dist z w) = Real.cosh (dist z' w') := by
  rw [le_antisymm_iff, dist_le_iff, dist_le_iff, ← le_antisymm_iff]

/-- Two points are equally far from `z`, without fractions. -/
theorem same_dist {z a b : ℍ} : dist z a = dist z b ↔
    ((z.re - a.re) ^ 2 + (z.im - a.im) ^ 2) * b.im =
      ((z.re - b.re) ^ 2 + (z.im - b.im) ^ 2) * a.im := by
  have hz := z.im_pos
  have ha := a.im_pos
  have hb := b.im_pos
  rw [dist_eq_iff, cosh_dist', cosh_dist', add_right_inj,
    div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    refine mul_left_cancel₀ (mul_pos two_pos hz).ne' ?_
    linear_combination h
  · intro h
    linear_combination (2 * z.im) * h

/-- The mirror whose line is the vertical line `Re z = x`. -/
theorem vertical (x : ℝ) : ∃ m : ℍ → ℍ, IsMirror m ∧ ∀ z, m z = z ↔ z.re = x := by
  have hne : pt (x - 1) 1 one_pos ≠ pt (x + 1) 1 one_pos := fun h => by
    have := congrArg UpperHalfPlane.re h
    simp only [pt_re] at this
    linarith
  obtain ⟨⟨m, ⟨hm, h1⟩, -⟩, h2⟩ := bisector hne
  refine ⟨m, hm, fun z => ?_⟩
  have : m z = z ↔ dist z (pt (x - 1) 1 one_pos) = dist z (pt (x + 1) 1 one_pos) := by
    have := Set.ext_iff.mp (h2 m hm h1) z
    exact this
  rw [this, same_dist]
  simp only [pt_re, pt_im]
  constructor <;> intro h
  · linear_combination h / 4
  · rw [h]
    ring

/-- The mirror whose line is the half-circle with the centre `c` and the radius `r`; it exchanges
`c + 2 r i` and `c + (r/2) i`. -/
theorem half_circle (c : ℝ) {r : ℝ} (hr : 0 < r) : ∃ m : ℍ → ℍ, IsMirror m ∧
    (∀ z, m z = z ↔ (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2) ∧
      m (pt c (2 * r) (by positivity)) = pt c (r / 2) (by positivity) := by
  have hne : pt c (2 * r) (by positivity) ≠ pt c (r / 2) (by positivity) := fun h => by
    have := congrArg UpperHalfPlane.im h
    simp only [pt_im] at this
    linarith
  obtain ⟨⟨m, ⟨hm, h1⟩, -⟩, h2⟩ := bisector hne
  refine ⟨m, hm, fun z => ?_, h1⟩
  have : m z = z ↔
      dist z (pt c (2 * r) (by positivity)) = dist z (pt c (r / 2) (by positivity)) := by
    have := Set.ext_iff.mp (h2 m hm h1) z
    exact this
  rw [this, same_dist]
  simp only [pt_re, pt_im]
  constructor <;> intro h
  · refine mul_left_cancel₀ hr.ne' ?_
    linear_combination (-2 / 3) * h
  · linear_combination (-3 / 2 * r) * h

/-- On a vertical line the distance is the logarithm of the ratio of the heights. -/
theorem dist_up {t : ℝ} (ht : 0 ≤ t) :
    dist (pt 0 1 one_pos) (pt 0 (Real.exp t) (Real.exp_pos _)) = t := by
  rw [UpperHalfPlane.dist_of_re_eq (by simp), pt_im, pt_im, Real.log_one, Real.log_exp, dist_comm,
    Real.dist_0_eq_abs, abs_of_nonneg ht]

/-- Two points of the hyperbolic plane can be moved to the vertical line `Re z = 0`. -/
theorem to_axis {P Q : ℍ} (h : P ≠ Q) : ∃ J : ℍ ≃ᵢ ℍ, J P = pt 0 1 one_pos ∧
    J Q = pt 0 (Real.exp (dist P Q)) (Real.exp_pos _) ∧
      ∀ b : ℍ → ℍ, IsMirror b → b P = P → b Q = Q → ∀ z, b z = z ↔ (J z).re = 0 := by
  obtain ⟨J, h1, h2⟩ := move_segment (dist_up dist_nonneg).symm
  refine ⟨J, h1, h2, fun b hb bP bQ z => ?_⟩
  obtain ⟨m, hm, hf⟩ := vertical 0
  have hne : pt 0 1 one_pos ≠ pt 0 (Real.exp (dist P Q)) (Real.exp_pos _) := by
    rw [← h1, ← h2]
    exact fun e => h (J.injective e)
  have h3 : ∀ w, (J ∘ b ∘ J.symm) (J w) = J (b w) := fun w => by simp
  have e : J ∘ b ∘ J.symm = m := (one_mirror hne).unique
    ⟨(moved_mirror hb J).1, by rw [← h1, h3, bP], by rw [← h2, h3, bQ]⟩
    ⟨hm, (hf _).mpr rfl, (hf _).mpr rfl⟩
  rw [← hf (J z), ← e, h3]
  exact J.injective.eq_iff.symm

theorem half_not_axiomVE : ¬AxiomVE ℍ := by
  rintro ⟨a, B, ha, hB, h⟩
  obtain ⟨-, -, P, Q, hPQ, aP, aQ⟩ := id ha
  obtain ⟨J, -, -, hJ⟩ := to_axis hPQ
  have hx : (J B).re ≠ 0 := fun h0 => hB ((hJ a ha aP aQ B).mpr h0)
  set x := (J B).re with hxd
  set y := (J B).im with hyd
  have hy : 0 < y := (J B).im_pos
  have hx2 : 0 < x ^ 2 := by positivity
  have hr2 : 0 < (x ^ 2 + y ^ 2) * y ^ 2 / x ^ 2 := by positivity
  obtain ⟨m, hm, hmf⟩ := vertical x
  obtain ⟨n, hn, hnf, -⟩ := half_circle ((x ^ 2 + y ^ 2) / x) (Real.sqrt_pos.mpr hr2)
  have hnf' : ∀ z : ℍ, n z = z ↔
      z.re ^ 2 + z.im ^ 2 + (x ^ 2 + y ^ 2) = 2 * z.re * ((x ^ 2 + y ^ 2) / x) := by
    intro z
    rw [hnf, Real.sq_sqrt hr2.le]
    have e : ((x ^ 2 + y ^ 2) / x) ^ 2 - (x ^ 2 + y ^ 2) * y ^ 2 / x ^ 2 = x ^ 2 + y ^ 2 := by
      field_simp
      ring
    constructor <;> intro h0
    · linear_combination h0 - e
    · linear_combination h0 + e
  have back : ∀ {k : ℍ → ℍ} (Z : ℍ), (J.symm ∘ k ∘ J) Z = Z ↔ k (J Z) = J Z := fun {k} Z => by
    rw [Function.comp_apply, Function.comp_apply, J.symm_apply_eq]
  have e := h (J.symm ∘ m ∘ J) (J.symm ∘ n ∘ J) (moved_mirror hm J.symm).1
    (moved_mirror hn J.symm).1
    ((back B).mpr ((hmf _).mpr rfl)) ((back B).mpr ((hnf' _).mpr (by
      rw [← hxd, ← hyd]
      field_simp
      ring)))
    (fun Z hZ h0 => hx (by
      rw [back, hmf] at h0
      rw [← h0]
      exact (hJ a ha aP aQ Z).mp hZ))
    (fun Z hZ h0 => by
      rw [back, hnf', (hJ a ha aP aQ Z).mp hZ] at h0
      have := (J Z).im_pos
      nlinarith)
  -- the two lines are different
  have h1 : (J.symm ∘ m ∘ J) (J.symm (pt x (2 * y) (by positivity))) =
      J.symm (pt x (2 * y) (by positivity)) := by
    rw [back, J.apply_symm_apply, hmf, pt_re]
  rw [e, back, J.apply_symm_apply, hnf', pt_re, pt_im] at h1
  have h2 : 2 * x * ((x ^ 2 + y ^ 2) / x) = 2 * (x ^ 2 + y ^ 2) := by
    field_simp
  rw [h2] at h1
  nlinarith

theorem half_not_perpMeets : ¬PerpMeets ℍ := by
  intro h
  have s2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨a, ha, haf⟩ := vertical 0
  obtain ⟨b, hb, hbf, -⟩ := half_circle 1 (Real.sqrt_pos.mpr two_pos)
  obtain ⟨p, hp, hpf, hps⟩ := half_circle 0 (by norm_num : (0 : ℝ) < 3)
  obtain ⟨n, hn, hnf, hns⟩ := half_circle 0 one_pos
  have perp : ∀ {r : ℝ} (hr : 0 < r) {m : ℍ → ℍ}, IsMirror m →
      m (pt 0 (2 * r) (by positivity)) = pt 0 (r / 2) (by positivity) → Perp m a := by
    intro r hr m hm hs
    refine perp_of_swap hm ha (fun e => ?_) hs ((haf _).mpr rfl) ((haf _).mpr rfl)
    have := congrArg UpperHalfPlane.im e
    simp only [pt_im] at this
    linarith
  have hO : a (pt 0 1 one_pos) = pt 0 1 one_pos := (haf _).mpr rfl
  have bO : b (pt 0 1 one_pos) = pt 0 1 one_pos := (hbf _).mpr (by rw [s2]; norm_num [pt_re, pt_im])
  obtain ⟨Z, h1, h2⟩ := h a b p ha hb hp ⟨_, hO, bO⟩ (fun hab => by
      have e : b = n := (one_perp ha (pt 0 1 one_pos)).unique ⟨hb, ⟨hab.1.symm, hab.2.symm⟩, bO⟩
        ⟨hn, perp one_pos hn hns, (hnf _).mpr (by norm_num [pt_re, pt_im])⟩
      have h1 : b (pt 1 (√2) (Real.sqrt_pos.mpr two_pos)) = pt 1 (√2) (Real.sqrt_pos.mpr two_pos) :=
        (hbf _).mpr (by simp)
      rw [e, hnf, pt_re, pt_im, s2] at h1
      norm_num at h1) (by
      have := perp (by norm_num) hp hps
      exact ⟨this.1.symm, this.2.symm⟩)
  rw [hbf, s2] at h1
  rw [hpf] at h2
  have := Z.im_pos
  have hx : Z.re = 4 := by linarith
  rw [hx] at h2
  nlinarith

/-- The half-circle with the centre `0` through the height `r` is the perpendicular of the line
`Re z = 0` at that point. -/
theorem perp_circle {a b : ℍ → ℍ} (ha : IsMirror a) (hb : IsMirror b)
    (hbf : ∀ z, b z = z ↔ z.re = 0)
    (h : Perp a b) {r : ℝ} (hr : 0 < r) (haf : a (pt 0 r hr) = pt 0 r hr) (z : ℍ) :
    a z = z ↔ z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
  obtain ⟨n, hn, hnf, hns⟩ := half_circle 0 hr
  have hp : Perp n b := by
    refine perp_of_swap hn hb (fun e => ?_) hns ((hbf _).mpr rfl) ((hbf _).mpr rfl)
    have := congrArg UpperHalfPlane.im e
    simp only [pt_im] at this
    linarith
  have e : a = n := (one_perp hb (pt 0 r hr)).unique ⟨ha, h, haf⟩ ⟨hn, hp, (hnf _).mpr (by simp)⟩
  rw [e, hnf, sub_zero]

theorem shortest_real {T x y x' y' : ℝ} (hT1 : 1 < T) (hy : 0 < y) (hy' : 0 < y')
    (hZ : x ^ 2 + y ^ 2 = 1 ^ 2) (hW : x' ^ 2 + y' ^ 2 = T ^ 2) :
    1 + (T - 1) ^ 2 / (2 * T) ≤ 1 + ((x - x') ^ 2 + (y - y') ^ 2) / (2 * (y * y')) ∧
      (1 + ((x - x') ^ 2 + (y - y') ^ 2) / (2 * (y * y')) = 1 + (T - 1) ^ 2 / (2 * T) →
        x = 0 ∧ y = 1 ∧ x' = 0 ∧ y' = T) := by
  have hT0 : 0 < T := by linarith
  have k1 : x * x' + y * y' ≤ T := by
    have h3 : (x * x' + y * y') ^ 2 ≤ T ^ 2 := by
      have e : T ^ 2 = (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) := by rw [hZ, hW]; ring
      rw [e]
      nlinarith [sq_nonneg (x * y' - y * x')]
    exact (abs_le_of_sq_le_sq' h3 hT0.le).2
  have y1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have yT : y' ≤ T := by nlinarith [sq_nonneg x']
  have hyy : 0 < y * y' := mul_pos hy hy'
  have k2 : y * y' ≤ T := by
    calc y * y' ≤ 1 * T := mul_le_mul y1 yT hy'.le zero_le_one
      _ = T := one_mul T
  have k3 : (T - 1) ^ 2 ≤ (x - x') ^ 2 + (y - y') ^ 2 := by
    have e : (x - x') ^ 2 + (y - y') ^ 2 = 1 + T ^ 2 - 2 * (x * x' + y * y') := by
      linear_combination hZ + hW
    rw [e]
    linarith
  have k4 : 0 < (T - 1) ^ 2 := pow_pos (by linarith) 2
  constructor
  · rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul k3 k2 hyy.le (k4.le.trans k3)
    linarith
  · intro h3
    rw [add_right_inj, div_eq_div_iff (by positivity) (by positivity)] at h3
    have k5 : T ≤ y * y' := by
      by_contra hcon
      push Not at hcon
      have t1 := mul_lt_mul_of_pos_left hcon k4
      have t2 := mul_le_mul_of_nonneg_right k3 hT0.le
      linarith
    have k6 : y = 1 := by
      by_contra hcon
      have : y < 1 := lt_of_le_of_ne y1 hcon
      have := mul_lt_mul_of_pos_right this hy'
      linarith
    have k7 : y' = T := by
      rw [k6, one_mul] at k5
      exact le_antisymm yT k5
    rw [k6] at hZ
    rw [k7] at hW
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp (by linarith), k6,
      pow_eq_zero_iff two_ne_zero |>.mp (by linarith), k7⟩

/-- **The common perpendicular is the shortest way** between two lines of the hyperbolic plane, and
the only shortest one. -/
theorem shortest {a b c : ℍ → ℍ} (ha : IsMirror a) (hb : IsMirror b) (hc : IsMirror c) (hac : a ≠ c)
    (hab : Perp a b) (hcb : Perp c b) {P Q Z W : ℍ} (aP : a P = P) (bP : b P = P) (cQ : c Q = Q)
    (bQ : b Q = Q) (aZ : a Z = Z) (cW : c W = W) :
    dist P Q ≤ dist Z W ∧ (dist Z W = dist P Q → Z = P ∧ W = Q) := by
  have hPQ : P ≠ Q := fun e => not_point_and_perp ha hc hb hac hab hcb P ⟨aP, by rw [e, cQ]⟩
  obtain ⟨J, h1, h2, hJ⟩ := to_axis hPQ
  set T := Real.exp (dist P Q) with hT
  have hT1 : 1 < T := by
    rw [hT, Real.one_lt_exp_iff]
    exact dist_pos.mpr hPQ
  have hT0 : 0 < T := by linarith
  have moved : ∀ {k : ℍ → ℍ} (w : ℍ), (J ∘ k ∘ J.symm) (J w) = J (k w) := fun {k} w => by simp
  have perp : ∀ {k : ℍ → ℍ}, Perp k b → Perp (J ∘ k ∘ J.symm) (J ∘ b ∘ J.symm) := by
    rintro k ⟨h3, h4⟩
    refine ⟨fun e => h3 (funext fun w => J.injective ?_), funext fun w => ?_⟩
    · rw [← moved, ← moved, e]
    · have := congrFun h4 (J.symm w)
      simp only [Function.comp_apply] at this
      simp [this]
  have hbf : ∀ z, (J ∘ b ∘ J.symm) z = z ↔ z.re = 0 := fun z => by
    have := hJ b hb bP bQ (J.symm z)
    rw [J.apply_symm_apply] at this
    rw [← this, Function.comp_apply, Function.comp_apply, ← J.eq_symm_apply]
  have hZ := (perp_circle (moved_mirror ha J).1 (moved_mirror hb J).1 hbf (perp hab) one_pos
    (by rw [← h1, moved, aP]) (J Z)).mp (by rw [moved, aZ])
  have hW := (perp_circle (moved_mirror hc J).1 (moved_mirror hb J).1 hbf (perp hcb) hT0
    (by rw [← h2, moved, cQ]) (J W)).mp (by rw [moved, cW])
  have e1 : dist P Q = dist (J P) (J Q) := (J.dist_eq P Q).symm
  have e2 : dist Z W = dist (J Z) (J W) := (J.dist_eq Z W).symm
  have hy := (J Z).im_pos
  have hy' := (J W).im_pos
  set x := (J Z).re with hx
  set y := (J Z).im with hyd
  set x' := (J W).re with hx'
  set y' := (J W).im with hyd'
  have c1 : Real.cosh (dist (J P) (J Q)) = 1 + (T - 1) ^ 2 / (2 * T) := by
    rw [h1, h2, cosh_dist']
    simp only [pt_re, pt_im]
    congr 1
    field_simp
    ring
  have c2 : Real.cosh (dist (J Z) (J W)) = 1 + ((x - x') ^ 2 + (y - y') ^ 2) / (2 * (y * y')) := by
    rw [cosh_dist', ← hx, ← hyd, ← hx', ← hyd', mul_assoc]
  obtain ⟨k1, k2⟩ := shortest_real hT1 hy hy' hZ hW
  constructor
  · rw [e1, e2, dist_le_iff, c1, c2]
    exact k1
  · intro h3
    rw [e1, e2, dist_eq_iff, c1, c2] at h3
    obtain ⟨m1, m2, m3, m4⟩ := k2 h3
    exact ⟨J.injective (h1 ▸ ext_pt m1 m2), J.injective (h2 ▸ ext_pt m3 m4)⟩

theorem half_not_rectangle : ¬Rectangle ℍ := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, hac, hbd, h1, h2, h3, h4⟩
  have sy : ∀ {m n : ℍ → ℍ}, Perp m n → Perp n m := fun h => ⟨h.1.symm, h.2.symm⟩
  obtain ⟨P, ⟨aP, bP⟩, -⟩ := perp_meet ha hb h1
  obtain ⟨Q, ⟨cQ, bQ⟩, -⟩ := perp_meet hc hb (sy h2)
  obtain ⟨P', ⟨aP', dP'⟩, -⟩ := perp_meet ha hd (sy h4)
  obtain ⟨Q', ⟨cQ', dQ'⟩, -⟩ := perp_meet hc hd h3
  have k1 := shortest ha hb hc hac h1 (sy h2) aP bP cQ bQ aP' cQ'
  have k2 := shortest ha hd hc hac (sy h4) h3 aP' dP' cQ' dQ' aP cQ
  obtain ⟨e1, e2⟩ := k1.2 (le_antisymm k2.1 k1.1)
  have hPQ : P ≠ Q := fun e => not_point_and_perp ha hc hb hac h1 (sy h2) P ⟨aP, by rw [e, cQ]⟩
  exact hbd ((one_mirror hPQ).unique ⟨hb, bP, bQ⟩ ⟨hd, e1 ▸ dP', e2 ▸ dQ'⟩)

theorem half_not_circumcircle : ¬Circumcircle ℍ := by
  intro h
  have c1 : Real.cosh (dist (pt 1 1 one_pos) (pt 2 2 two_pos)) = 3 / 2 := by
    rw [cosh_dist']
    norm_num [pt_re, pt_im]
  have c2 : Real.cosh (dist (pt 2 2 two_pos) (pt 4 4 four_pos)) = 3 / 2 := by
    rw [cosh_dist']
    norm_num [pt_re, pt_im]
  have c3 : Real.cosh (dist (pt 1 1 one_pos) (pt 4 4 four_pos)) = 13 / 4 := by
    rw [cosh_dist']
    norm_num [pt_re, pt_im]
  obtain ⟨O, h1, h2⟩ := h (pt 1 1 one_pos) (pt 2 2 two_pos) (pt 4 4 four_pos) (by
    rintro ⟨s, hs, sA, sB, sC⟩
    obtain ⟨γ, hγ, hr⟩ := axis_line hs
    obtain ⟨α, hα⟩ : pt 1 1 one_pos ∈ range γ := hr ▸ sA
    obtain ⟨β, hβ⟩ : pt 2 2 two_pos ∈ range γ := hr ▸ sB
    obtain ⟨κ, hκ⟩ : pt 4 4 four_pos ∈ range γ := hr ▸ sC
    rw [← hα, ← hβ, hγ.dist_eq, Real.dist_eq, Real.cosh_abs] at c1
    rw [← hβ, ← hκ, hγ.dist_eq, Real.dist_eq, Real.cosh_abs] at c2
    rw [← hα, ← hκ, hγ.dist_eq, Real.dist_eq, Real.cosh_abs,
      show α - κ = (α - β) + (β - κ) by ring, Real.cosh_add, c1, c2] at c3
    have s1 := Real.cosh_sq (α - β)
    have s2 := Real.cosh_sq (β - κ)
    rw [c1] at s1
    rw [c2] at s2
    have e : Real.sinh (α - β) * Real.sinh (β - κ) = 1 := by linarith
    have e2 : (Real.sinh (α - β) * Real.sinh (β - κ)) ^ 2 = 25 / 16 := by
      rw [mul_pow]
      have t1 : Real.sinh (α - β) ^ 2 = 5 / 4 := by linarith
      have t2 : Real.sinh (β - κ) ^ 2 = 5 / 4 := by linarith
      rw [t1, t2]
      norm_num
    rw [e] at e2
    norm_num at e2)
  rw [same_dist] at h1 h2
  simp only [pt_re, pt_im] at h1 h2
  nlinarith

theorem half_not_equidistant : ¬Equidistant ℍ := by
  intro h
  have ha : IsMirror (Mirrors.vertical 0) := (vertical_iff.mpr ⟨0, rfl⟩).1
  have a1 : ∀ z : ℍ, (Mirrors.vertical 0 z).re = -z.re := fun z => by
    change (2 * ((0 : ℝ) : ℂ) - (starRingEnd ℂ) (z : ℂ)).re = -(z : ℂ).re
    rw [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_re, Complex.conj_re]
  have a2 : ∀ z : ℍ, (Mirrors.vertical 0 z).im = z.im := fun z => by
    change (2 * ((0 : ℝ) : ℂ) - (starRingEnd ℂ) (z : ℂ)).im = (z : ℂ).im
    rw [Complex.ofReal_zero, mul_zero, zero_sub, Complex.neg_im, Complex.conj_im, neg_neg]
  obtain ⟨b, hb, bB, hk⟩ := h _ (pt 1 1 one_pos) ha fun k => by
    have := congrArg UpperHalfPlane.re k
    rw [a1, pt_re] at this
    linarith
  -- the points of `b` lie on the rays `x = ± y`
  have key : ∀ (x y : ℝ) (hy : 0 < y), b (pt x y hy) = pt x y hy → x ^ 2 = y ^ 2 := by
    intro x y hy hf
    have := hk _ hf
    rw [dist_eq_iff, cosh_dist', cosh_dist', a1, a1, a2, a2] at this
    simp only [pt_re, pt_im, sub_self] at this
    field_simp at this
    linarith
  -- the equation of `b`
  obtain ⟨P, hP⟩ := hb.2.1
  have hf : ∀ z, b z = z ↔ dist z P = dist z (b P) := Set.ext_iff.mp ((bisector hP.symm).2 b hb rfl)
  set Q := b P with hQ
  set α := Q.im - P.im with hα
  set β := -2 * (P.re * Q.im - Q.re * P.im) with hβ
  have eq : ∀ (x y : ℝ) (hy : 0 < y), b (pt x y hy) = pt x y hy ↔
      α * (x ^ 2 + y ^ 2) + β * x +
        ((P.re ^ 2 + P.im ^ 2) * Q.im - (Q.re ^ 2 + Q.im ^ 2) * P.im) = 0 := by
    intro x y hy
    rw [hf, same_dist, pt_re, pt_im, hα, hβ]
    constructor <;> intro h <;> linear_combination h
  have e1 := (eq 1 1 one_pos).mp bB
  by_cases h0 : α = 0
  · have := key 1 2 two_pos ((eq 1 2 two_pos).mpr (by rw [h0] at e1 ⊢; linear_combination e1))
    norm_num at this
  · set c := β / α with hc
    have hcα : c * α = β := div_mul_cancel₀ _ h0
    have step : ∀ s : ℝ, 0 < s → s * (3 + |c|) ≤ 1 → 2 * s = -(4 + c) := by
      intro s hs h1
      have k1 : s * c ≤ s * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hs.le
      have k2 : s < 1 := by nlinarith [abs_nonneg c]
      have hw : 0 < 1 - s * (2 + c) - s ^ 2 := by nlinarith
      have hy2 := Real.sq_sqrt hw.le
      have := key (1 + s) _ (Real.sqrt_pos.mpr hw) ((eq _ _ _).mpr (by
        rw [hy2, ← hcα]
        rw [← hcα] at e1
        linear_combination e1))
      rw [hy2] at this
      refine mul_left_cancel₀ hs.ne' ?_
      linear_combination this
    have h3 : 0 < 3 + |c| := by positivity
    have s1 := step (1 / (3 + |c|)) (by positivity) (by rw [one_div_mul_cancel h3.ne'])
    have s2 := step (1 / (3 + |c|) / 2) (by positivity) (by
      rw [div_mul_eq_mul_div, one_div_mul_cancel h3.ne']; norm_num)
    have : (0 : ℝ) < 1 / (3 + |c|) := by positivity
    linarith

/-! A similarity of the hyperbolic plane keeps the unit of length. -/

/-- **Ptolemy's inequality** for a map of the half-plane that multiplies all distances by `K`. -/
theorem ptolemy {g : ℍ → ℍ} {K : ℝ} (hg : ∀ P Q, dist (g P) (g Q) = K * dist P Q) (a b c d : ℍ) :
    Real.sinh (K * dist a c / 2) * Real.sinh (K * dist b d / 2) ≤
      Real.sinh (K * dist a b / 2) * Real.sinh (K * dist c d / 2) +
        Real.sinh (K * dist b c / 2) * Real.sinh (K * dist a d / 2) := by
  simp only [← hg, UpperHalfPlane.sinh_half_dist]
  have pos := fun z : ℍ => Real.sqrt_pos.mpr (g z).im_pos
  have h1 := pos a
  have h2 := pos b
  have h3 := pos c
  have h4 := pos d
  have sq := fun z w : ℍ => Real.sqrt_mul (g z).im_pos.le (g w).im
  rw [sq, sq, sq, sq, sq, sq]
  have P := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (g a : ℂ) (g b) (g c) (g d)
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  have e : ∀ p q r s : ℝ, 2 * (p * q) * (2 * (r * s)) = 4 * (p * q * r * s) :=
    fun p q r s => by ring
  rw [e, e, e]
  have E := div_le_div_of_nonneg_right P
    (by positivity : 0 ≤ 4 * (√(g a).im * √(g b).im * √(g c).im * √(g d).im))
  rw [add_div] at E
  convert E using 2 <;> ring

theorem half_not_similar : ¬Similar ℍ := by
  -- it is enough to exclude a coefficient greater than `1`
  have main : ∀ (f : ℍ → ℍ) (k : ℝ), 1 < k → ¬∀ P Q, dist (f P) (f Q) = k * dist P Q := by
    intro f k hk hf
    have it : ∀ (n : ℕ) P Q, dist (f^[n] P) (f^[n] Q) = k ^ n * dist P Q := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro P Q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih, pow_succ]
        ring
    -- a square with the centre `i`
    let a := pt 0 2 two_pos
    let b := pt (3 / 5) (4 / 5) (by norm_num)
    let c := pt 0 (1 / 2) (by norm_num)
    let d := pt (-3 / 5) (4 / 5) (by norm_num)
    have ab : Real.cosh (dist a b) = 25 / 16 := by rw [cosh_dist']; norm_num [a, b]
    have bc : Real.cosh (dist b c) = 25 / 16 := by rw [cosh_dist']; norm_num [b, c]
    have cd : Real.cosh (dist c d) = 25 / 16 := by rw [cosh_dist']; norm_num [c, d]
    have ad : Real.cosh (dist a d) = 25 / 16 := by rw [cosh_dist']; norm_num [a, d]
    have ac : Real.cosh (dist a c) = 17 / 8 := by rw [cosh_dist']; norm_num [a, c]
    have bd : Real.cosh (dist b d) = 17 / 8 := by rw [cosh_dist']; norm_num [b, d]
    have e1 : dist b c = dist a b := dist_eq_iff.mpr (by rw [bc, ab])
    have e2 : dist c d = dist a b := dist_eq_iff.mpr (by rw [cd, ab])
    have e3 : dist a d = dist a b := dist_eq_iff.mpr (by rw [ad, ab])
    have e4 : dist b d = dist a c := dist_eq_iff.mpr (by rw [bd, ac])
    set s := dist a b with hs
    set r := dist a c with hr
    have hs0 : 0 < s := dist_pos.mpr fun e => by
      have := congrArg UpperHalfPlane.re e
      norm_num [a, b] at this
    have hsr : s < r := by
      by_contra hcon
      push Not at hcon
      rw [hs, hr, dist_le_iff, ab, ac] at hcon
      norm_num at hcon
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / (r - s)) hk
    have hn2 : 4 < k ^ n * (r - s) := by rwa [div_lt_iff₀ (by linarith)] at hn
    have hk0 : 0 < k ^ n := pow_pos (by linarith) n
    have P := ptolemy (it n) a b c d
    rw [← hs, ← hr, e1, e2, e3, e4] at P
    set A := k ^ n * s / 2 with hA
    have hA0 : 0 < Real.sinh A := Real.sinh_pos_iff.mpr (by positivity)
    have eB : k ^ n * r / 2 = A + k ^ n * (r - s) / 2 := by rw [hA]; ring
    have h2 : 2 * Real.sinh A ≤ Real.sinh (k ^ n * r / 2) := by
      rw [eB, Real.sinh_add]
      have c1 : 2 ≤ Real.cosh (k ^ n * (r - s) / 2) := by
        have := Real.add_one_le_exp (k ^ n * (r - s) / 2)
        have := Real.exp_pos (-(k ^ n * (r - s) / 2))
        rw [Real.cosh_eq]
        have h3 : 4 ≤ Real.exp (k ^ n * (r - s) / 2) := by
          have h4 := Real.quadratic_le_exp_of_nonneg (x := k ^ n * (r - s) / 2) (by linarith)
          nlinarith
        linarith
      have c2 : 0 ≤ Real.cosh A * Real.sinh (k ^ n * (r - s) / 2) :=
        mul_nonneg (Real.cosh_pos A).le (Real.sinh_nonneg_iff.mpr (by linarith))
      nlinarith
    nlinarith
  rintro ⟨f, k, hk, hk1, hf⟩
  rcases lt_or_gt_of_ne hk1 with h | h
  · refine main f.symm k⁻¹ ((one_lt_inv₀ hk).mpr h) fun P Q => ?_
    have := hf (f.symm P) (f.symm Q)
    rw [f.apply_symm_apply, f.apply_symm_apply] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  · exact main f k h hf

/-! ### The theorem -/

theorem Playfair.axiomVE {X : Type*} [MetricSpace X] (h : Playfair X) {a : X → X} {B : X}
    (ha : IsMirror a) (hB : a B ≠ B) : AxiomVE X :=
  ⟨a, B, ha, hB, fun _ _ hb hc bB cB h1 h2 => (h a B ha hB).unique ⟨hb, bB, h1⟩ ⟨hc, cB, h2⟩⟩

theorem euclid_axiomVE : AxiomVE ℂ := by
  have u1 : (![1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![1, 0, 0] : Fin 3 → ℝ) 1 ^ 2 = 1 := by simp
  refine euclid_playfair.axiomVE (a := lineMirror ![1, 0, 0]) (B := 1)
    (euclid_line_iff.mpr ⟨_, u1, rfl⟩) fun h => ?_
  rw [fix_line u1] at h
  simp at h

theorem half_not_playfair : ¬Playfair ℍ := by
  intro h
  obtain ⟨a, ha, haf⟩ := vertical 0
  refine half_not_axiomVE (h.axiomVE ha (B := pt 1 1 one_pos) fun h1 => ?_)
  rw [haf, pt_re] at h1
  norm_num at h1

/-- **Theorem 26.2** (its statements 4°, 5°, 8° and 10°, with axiom VE, Playfair's axiom and the
postulate of Wallis). In an absolute plane, that is, in a metric space similar to Euclid's plane or
to the hyperbolic plane, with its lines given by their mirrors, the following are equivalent: the
plane is Euclid's; for one line and one point off it at most one line through the point misses the
line; for every line and every point off it exactly one does; the perpendiculars of one arm of an
angle that is not right meet the other arm; there is a rectangle; the points on one side of a line
at one distance from it lie on a line; through any three points not on one line passes a circle;
there is a similarity whose coefficient is not `1`. -/
theorem disguises (X : Type*) [MetricSpace X] [AbsolutePlane X] : List.TFAE
    [Nonempty (X ≃ᵈ ℂ), AxiomVE X, Playfair X, PerpMeets X, Rectangle X, Equidistant X,
      Circumcircle X, Similar X] := by
  have H : ∀ {S : Prop}, (∀ e : X ≃ᵈ ℍ, ¬S) → S → Nonempty (X ≃ᵈ ℂ) := fun h s =>
    (AbsolutePlane.similar (X := X)).resolve_right fun ⟨e⟩ => h e s
  tfae_have 1 → 2 := fun ⟨e⟩ => euclid_axiomVE.seen e.symm
  tfae_have 1 → 3 := fun ⟨e⟩ => euclid_playfair.seen e.symm
  tfae_have 1 → 4 := fun ⟨e⟩ => euclid_perpMeets.seen e.symm
  tfae_have 1 → 5 := fun ⟨e⟩ => euclid_rectangle.seen e.symm
  tfae_have 1 → 6 := fun ⟨e⟩ => euclid_equidistant.seen e.symm
  tfae_have 1 → 7 := fun ⟨e⟩ => euclid_circumcircle.seen e.symm
  tfae_have 1 → 8 := fun ⟨e⟩ => euclid_similar.seen e.symm
  tfae_have 2 → 1 := H fun e h => half_not_axiomVE (h.seen e)
  tfae_have 3 → 1 := H fun e h => half_not_playfair (h.seen e)
  tfae_have 4 → 1 := H fun e h => half_not_perpMeets (h.seen e)
  tfae_have 5 → 1 := H fun e h => half_not_rectangle (h.seen e)
  tfae_have 6 → 1 := H fun e h => half_not_equidistant (h.seen e)
  tfae_have 7 → 1 := H fun e h => half_not_circumcircle (h.seen e)
  tfae_have 8 → 1 := H fun e h => half_not_similar (h.seen e)
  tfae_finish

/-- The two absolute planes are different: no change of the unit of length turns one into the
other. -/
theorem two_planes : IsEmpty (ℂ ≃ᵈ ℍ) :=
  ⟨fun e => half_not_similar (euclid_similar.seen e)⟩

/-- **The hyperbolic plane has its own unit of length**: a similarity of it is an isometry. -/
theorem half_rigid (f : ℍ ≃ ℍ) {k : ℝ} (hk : 0 < k) (hf : ∀ P Q, dist (f P) (f Q) = k * dist P Q) :
    k = 1 := by
  by_contra h
  exact half_not_similar ⟨f, k, hk, h, hf⟩

/-! ## 2. Continuity and measure -/

/-- **Theorem 21.1**: some multiple of the shorter segment just overtakes the longer one. -/
theorem overtake {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ n : ℕ, ((n : ℝ) - 1) * a ≤ b ∧ b < n * a := by
  refine ⟨⌊b / a⌋₊ + 1, ?_, ?_⟩
  · push_cast
    rw [add_sub_cancel_right, ← le_div_iff₀ ha]
    exact Nat.floor_le (div_pos (ha.trans hab) ha).le
  · push_cast
    rw [← div_lt_iff₀ ha]
    exact Nat.lt_floor_add_one _

/-- **Theorem 21.2**: halving any segment `c` often enough gives a dyadic multiple of it between `a`
and `b`. -/
theorem dyadic_between {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    ∃ m n : ℕ, a < m / 2 ^ n * c ∧ m / 2 ^ n * c < b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / (b - a)) (one_lt_two (α := ℝ))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : c / 2 ^ n < b - a := by
    rw [div_lt_iff₀ (by linarith)] at hn
    rw [div_lt_iff₀ h2]
    linarith
  have h4 : 0 < c / 2 ^ n := by positivity
  have e : ∀ x : ℝ, x / 2 ^ n * c = x * (c / 2 ^ n) := fun x => by ring
  refine ⟨⌊a / (c / 2 ^ n)⌋₊ + 1, n, ?_, ?_⟩
  · rw [e, ← div_lt_iff₀ h4]
    exact_mod_cast Nat.lt_floor_add_one _
  · rw [e]
    have := Nat.floor_le (div_pos ha h4).le
    rw [le_div_iff₀ h4] at this
    push_cast
    nlinarith

/-- **Theorem 21.3**: a Cantor sequence pins down exactly one point. -/
theorem cantor_sequence {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) (ha : Monotone a) (hb : Antitone b)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ n, b n - a n < ε) : ∃! x, ∀ n, x ∈ Icc (a n) (b n) := by
  have hle : ∀ m n, a m ≤ b n := fun m n =>
    (ha (le_max_left m n)).trans ((hab _).trans (hb (le_max_right m n)))
  have hbd : BddAbove (range a) := ⟨b 0, by rintro _ ⟨m, rfl⟩; exact hle m 0⟩
  refine ⟨⨆ n, a n, fun n => ⟨le_ciSup hbd n, ciSup_le fun m => hle m n⟩, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := h0 |y - ⨆ n, a n| (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h1 := hy n
  have h2 : (⨆ n, a n) ∈ Icc (a n) (b n) := ⟨le_ciSup hbd n, ciSup_le fun m => hle m n⟩
  have := abs_sub_le_iff.mpr ⟨sub_le_sub h1.2 h2.1, sub_le_sub h2.2 h1.1⟩
  linarith

/-- **Theorem 21.5 (Dedekind's theorem for a line).** Two sets fill the line, are disjoint and not
empty, and no point of either is between two points of the other. Then exactly one point `X`
separates them. -/
theorem dedekind {M N : Set ℝ} (hc : M ∪ N = univ) (hd : Disjoint M N) (hM : M.Nonempty)
    (hN : N.Nonempty) (h1 : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ N, ¬(x < z ∧ z < y))
    (h2 : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ M, ¬(x < z ∧ z < y)) :
    ∃! X, (M \ {X} ⊆ Iio X ∧ N \ {X} ⊆ Ioi X) ∨ (M \ {X} ⊆ Ioi X ∧ N \ {X} ⊆ Iio X) := by
  wlog hw : ∃ m ∈ M, ∃ n ∈ N, m < n generalizing M N
  · obtain ⟨m, hm⟩ := hM
    obtain ⟨n, hn⟩ := hN
    have hne : m ≠ n := fun e => Set.disjoint_left.mp hd hm (e ▸ hn)
    have hlt : n < m := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd ⟨m, hm, n, hn, h⟩ hw
      · exact h
    obtain ⟨X, hX, hu⟩ := this (M := N) (N := M) (by rw [union_comm, hc]) hd.symm ⟨n, hn⟩ ⟨m, hm⟩
      h2 h1 ⟨n, hn, m, hm, hlt⟩
    exact ⟨X, hX.symm.imp And.symm And.symm, fun Y hY => hu Y (hY.symm.imp And.symm And.symm)⟩
  obtain ⟨m, hm, n, hn, hmn⟩ := hw
  have nd : ∀ {x}, x ∈ M → x ∈ N → False := fun h h' => Set.disjoint_left.mp hd h h'
  -- every point of `M` is before every point of `N`
  have key : ∀ x ∈ M, ∀ y ∈ N, x < y := by
    intro x hx y hy
    by_contra hxy
    have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) fun e => nd hx (e ▸ hy)
    have hym : y < m := by
      by_contra h3
      exact h1 m hm x hx y hy ⟨lt_of_le_of_ne (not_lt.mp h3) fun e => nd hm (e ▸ hy), hyx⟩
    exact h2 y hy n hn m hm ⟨hym, hmn⟩
  have hb : BddAbove M := ⟨n, fun x hx => (key x hx n hn).le⟩
  have cover : ∀ x, x ∈ M ∨ x ∈ N := fun x => (hc ▸ mem_univ x : x ∈ M ∪ N)
  set X := sSup M with hX
  have hXM : ∀ x ∈ M, x ≤ X := fun x hx => le_csSup hb hx
  have hXN : ∀ y ∈ N, X ≤ y := fun y hy => csSup_le ⟨m, hm⟩ fun x hx => (key x hx y hy).le
  refine ⟨X, Or.inl ⟨fun x hx => lt_of_le_of_ne (hXM x hx.1) hx.2,
    fun y hy => lt_of_le_of_ne (hXN y hy.1) (Ne.symm hy.2)⟩, fun Y hY => ?_⟩
  by_contra hne
  rcases hY with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨t, t1, t2⟩ := exists_between h
      rcases cover t with ht | ht
      · exact absurd (k1 ⟨ht, t1.ne'⟩) (not_lt.mpr t1.le)
      · exact absurd (hXN t ht) (not_le.mpr t2)
    · obtain ⟨t, t1, t2⟩ := exists_between h
      rcases cover t with ht | ht
      · exact absurd (hXM t ht) (not_le.mpr t1)
      · exact absurd (k2 ⟨ht, t2.ne⟩) (not_lt.mpr t2.le)
  · -- a point before `X` and before `Y` is in `M`, although `M` should be after `Y`
    have ht : min X Y - 1 ∈ M := by
      rcases cover (min X Y - 1) with h | h
      · exact h
      · have := hXN _ h
        have := min_le_left X Y
        linarith
    have := k1 ⟨ht, by
      have := min_le_right X Y
      simp only [mem_singleton_iff]
      intro e
      linarith⟩
    have h3 := min_le_right X Y
    simp only [mem_Ioi] at this
    linarith

/-- **Dedekind's theorem says as much as the least upper bound**, in every ordered field; with
`IntroLimits.five_faces`, as much as the axioms of Archimedes and Cantor together. -/
theorem dedekind_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ M N : Set F, M ∪ N = univ → M.Nonempty → N.Nonempty → (∀ x ∈ M, ∀ y ∈ N, x < y) →
      ∃ X, (∀ x ∈ M, x ≤ X) ∧ ∀ y ∈ N, X ≤ y) ↔
    ∀ S : Set F, S.Nonempty → BddAbove S → ∃ s, IsLUB S s := by
  constructor
  · rintro h S ⟨s₀, hs₀⟩ ⟨U, hU⟩
    by_cases hmax : ∃ s ∈ S, s ∈ upperBounds S
    · obtain ⟨s, hs, hsu⟩ := hmax
      exact ⟨s, hsu, fun V hV => hV hs⟩
    · push Not at hmax
      obtain ⟨X, h1, h2⟩ := h (upperBounds S)ᶜ (upperBounds S) (compl_union_self _)
        ⟨s₀, hmax s₀ hs₀⟩ ⟨U, hU⟩ (by
          intro x hx y hy
          simp only [mem_compl_iff, mem_upperBounds, not_forall, not_le] at hx
          obtain ⟨s, hs, hxs⟩ := hx
          exact hxs.trans_le (hy hs))
      exact ⟨X, fun s hs => h1 s (hmax s hs), fun V hV => h2 V hV⟩
  · intro h M N hc hM hN hlt
    obtain ⟨n, hn⟩ := hN
    obtain ⟨X, hX⟩ := h M hM ⟨n, fun x hx => (hlt x hx n hn).le⟩
    exact ⟨X, fun x hx => hX.1 hx, fun y hy => hX.2 fun x hx => (hlt x hx y hy).le⟩

/-- **The boundary ray** (Theorem 25.1), from Dedekind's theorem. Let `M` be the set of the angles
between `0` and `π / 2` under which a ray meets the line: with a ray every ray closer to the
perpendicular meets it, and beyond every meeting point there is another one. Then the rays that meet
the line are exactly those under the angles less than one angle `Π ≤ π / 2`. -/
theorem boundary_ray {M : Set ℝ} (h0 : M ⊆ Ioo 0 (Real.pi / 2)) (hne : M.Nonempty)
    (hdown : ∀ x ∈ M, ∀ y, 0 < y → y < x → y ∈ M) (hopen : ∀ x ∈ M, ∃ y ∈ M, x < y) :
    ∃! P, (0 < P ∧ P ≤ Real.pi / 2) ∧ M = Ioo 0 P := by
  have hb : BddAbove M := ⟨Real.pi / 2, fun x hx => (h0 hx).2.le⟩
  obtain ⟨m, hm⟩ := hne
  have hP : 0 < sSup M := (h0 hm).1.trans_le (le_csSup hb hm)
  have e : M = Ioo 0 (sSup M) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hopen x hx
      exact ⟨(h0 hx).1, hxy.trans_le (le_csSup hb hy)⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨m, hm⟩ hx2
      exact hdown y hy x hx1 hxy
  refine ⟨sSup M, ⟨⟨hP, csSup_le ⟨m, hm⟩ fun x hx => (h0 hx).2.le⟩, e⟩, ?_⟩
  rintro Q ⟨⟨hQ, -⟩, eQ⟩
  rw [eQ, csSup_Ioo hQ]

/-- **Theorem 22.2**: two measures of segments differ by a constant factor. A segment is given here
by its length in some unit; a measure is positive and adds when segments are laid end to end. -/
theorem measure_unique {L : ℝ → ℝ} (hpos : ∀ a, 0 < a → 0 < L a)
    (hadd : ∀ a b, 0 < a → 0 < b → L (a + b) = L a + L b) :
    ∃ l : ℝ, 0 < l ∧ ∀ a, 0 < a → L a = l * a := by
  have mono : ∀ {a b}, 0 < a → a < b → L a < L b := by
    intro a b ha hab
    have := hadd a (b - a) ha (by linarith)
    rw [add_sub_cancel] at this
    rw [this]
    linarith [hpos (b - a) (by linarith)]
  have mult : ∀ (n : ℕ) {a}, 0 < a → L ((n + 1 : ℕ) * a) = (n + 1 : ℕ) * L a := by
    intro n a ha
    induction n with
    | zero => simp
    | succ n ih =>
      have : ((n + 1 + 1 : ℕ) : ℝ) * a = (n + 1 : ℕ) * a + a := by push_cast; ring
      rw [this, hadd _ _ (by positivity) ha, ih]
      push_cast
      ring
  have h1 := hpos 1 one_pos
  refine ⟨L 1, h1, fun a ha => ?_⟩
  -- `|n L(a) - n a L(1)| ≤ L(1)` for every `n`
  have key : ∀ n : ℕ, |((n + 1 : ℕ) : ℝ) * (L a - L 1 * a)| ≤ L 1 := by
    intro n
    set x := ((n + 1 : ℕ) : ℝ) * a with hx
    have hx0 : 0 < x := by positivity
    have lo : (⌊x⌋₊ : ℝ) * L 1 ≤ L x := by
      rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
      · rw [h, Nat.cast_zero, zero_mul]
        exact (hpos x hx0).le
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have e := mult k one_pos
        rw [mul_one, ← Nat.succ_eq_add_one, ← hk] at e
        rw [← e]
        rcases (Nat.floor_le hx0.le).lt_or_eq with h2 | h2
        · exact (mono (by exact_mod_cast h) h2).le
        · rw [h2]
    have hi : L x ≤ (⌊x⌋₊ + 1 : ℝ) * L 1 := by
      have e := mult ⌊x⌋₊ one_pos
      rw [mul_one] at e
      push_cast at e
      rw [← e]
      exact (mono hx0 (Nat.lt_floor_add_one x)).le
    have f1 := Nat.floor_le hx0.le
    have f2 := Nat.lt_floor_add_one x
    have e2 : ((n + 1 : ℕ) : ℝ) * (L a - L 1 * a) = L x - x * L 1 := by
      rw [hx, mult n ha]
      ring
    rw [e2, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have h2 : 0 < |L a - L 1 * a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (L 1 / |L a - L 1 * a|)
  have h3 := key n
  rw [abs_mul, abs_of_nonneg (by positivity)] at h3
  rw [div_lt_iff₀ h2] at hn
  push_cast at h3
  nlinarith

/-- **Theorem 22.3**: for every segment `a₀` there is exactly one measure (as above) that gives it
the length `1`. -/
theorem measure_unit {a₀ : ℝ} (h0 : 0 < a₀) {L : ℝ → ℝ} (hpos : ∀ a, 0 < a → 0 < L a)
    (hadd : ∀ a b, 0 < a → 0 < b → L (a + b) = L a + L b) (h1 : L a₀ = 1) {a : ℝ} (ha : 0 < a) :
    L a = a / a₀ := by
  obtain ⟨l, -, hl⟩ := measure_unique hpos hadd
  rw [hl a₀ h0] at h1
  rw [hl a ha, eq_div_iff h0.ne']
  linear_combination a * h1

/-- **Halving again and again** (Theorems 22.3–22.4): after `k` halvings the segment `x` contains
`m_k = ⌊2ᵏ x⌋` pieces, `m_k / 2ᵏ ≤ x < (m_k + 1) / 2ᵏ`, and the next halving adds one binary digit.
-/
theorem halving {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ((⌊2 ^ k * x⌋₊ : ℝ) / 2 ^ k ≤ x ∧ x < (⌊2 ^ k * x⌋₊ + 1) / 2 ^ k) ∧
      (⌊2 ^ (k + 1) * x⌋₊ = 2 * ⌊2 ^ k * x⌋₊ ∨ ⌊2 ^ (k + 1) * x⌋₊ = 2 * ⌊2 ^ k * x⌋₊ + 1) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : 0 ≤ 2 ^ k * x := by positivity
  have f1 := Nat.floor_le h3
  have f2 := Nat.lt_floor_add_one (2 ^ k * x)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ h2]
    linarith
  · rw [lt_div_iff₀ h2]
    linarith
  · have h4 : 0 ≤ 2 ^ (k + 1) * x := by positivity
    have e : (2 : ℝ) ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
    have g1 := Nat.floor_le h4
    have g2 := Nat.lt_floor_add_one (2 ^ (k + 1) * x)
    rw [e] at g1 g2 ⊢
    have h5 : 2 * ⌊2 ^ k * x⌋₊ ≤ ⌊2 * (2 ^ k * x)⌋₊ := Nat.le_floor (by push_cast; linarith)
    have h6 : ⌊2 * (2 ^ k * x)⌋₊ < 2 * ⌊2 ^ k * x⌋₊ + 2 := by
      have : ((⌊2 * (2 ^ k * x)⌋₊ : ℕ) : ℝ) < ((2 * ⌊2 ^ k * x⌋₊ + 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    omega

/-- The segment of length `1/3`: the approximations `0, 1/4, 1/4, 5/16, 5/16, 21/64`. -/
theorem third_example : ([1, 2, 3, 4, 5, 6].map fun k => 2 ^ k / 3) = [0, 1, 2, 5, 10, 21] ∧
    (1 : ℚ) / 3 - 21 / 64 = 1 / 192 ∧ (1 : ℚ) / 192 < 1 / 64 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

/-! ## 3. Legendre's theorems and the regular solids, the arithmetic -/

/-- **The chain of Theorem 23.1**: `n (BC - AA₁) < BA + AC - BC` cannot hold for every `n`; with the
numbers of the text it fails at `n = 50`. -/
theorem chain_breaks {c d : ℝ} (hc : 0 < c) :
    (∃ n : ℕ, d ≤ n * c) ∧ ¬((50 : ℝ) * (1 - 0.99) < 0.5) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (d / c)
  exact ⟨⟨n, (div_le_iff₀ hc).mp hn⟩, by norm_num⟩

/-- **The defect adds** when a triangle is cut from `A` to a point `D` of the side `BC`: the angle
at `A` is `α₁ + α₂` and the angles at `D` add up to `π`. If both parts have a defect at least `0`
and the whole has the defect `0`, so have the parts. -/
theorem defect_adds {α₁ α₂ β γ ε ε' : ℝ} (h : ε + ε' = Real.pi) :
    Real.pi - (α₁ + α₂ + β + γ) =
        (Real.pi - (α₁ + β + ε)) + (Real.pi - (α₂ + ε' + γ)) ∧
      (0 ≤ Real.pi - (α₁ + β + ε) → 0 ≤ Real.pi - (α₂ + ε' + γ) → α₁ + α₂ + β + γ = Real.pi →
        α₁ + β + ε = Real.pi ∧ α₂ + ε' + γ = Real.pi) := by
  refine ⟨by linear_combination h, fun h1 h2 h3 => ⟨by linarith, by linarith⟩⟩

/-- Euler's formula and `p F = 2 E = q V` give `1/p + 1/q = 1/2 + 1/E`. -/
theorem solid_edges {p q V E F : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hE : E ≠ 0) (h1 : p * F = 2 * E)
    (h2 : q * V = 2 * E) (h3 : V - E + F = 2) : 1 / p + 1 / q = 1 / 2 + 1 / E := by
  rw [div_add_div _ _ hp hq, div_add_div _ _ two_ne_zero hE,
    div_eq_div_iff (mul_ne_zero hp hq) (mul_ne_zero two_ne_zero hE)]
  linear_combination p * q * h3 - p * h2 - q * h1

/-- The dodecahedron `{5, 3}` and the icosahedron `{3, 5}`. -/
theorem solid_example : ((1 : ℚ) / 5 + 1 / 3 = 8 / 15 ∧ (8 : ℚ) / 15 = 1 / 2 + 1 / 30) ∧
    ((2 : ℚ) * 30 / 5 = 12 ∧ (2 : ℚ) * 30 / 3 = 20 ∧ (20 : ℤ) - 30 + 12 = 2 ∧ 4 * 30 = 120) ∧
      (12 : ℤ) - 30 + 20 = 2 := by
  norm_num

/-- **Which faces fit around a vertex.** By Legendre's first theorem the angle of a regular polygon
with `p` sides is at most `(p - 2) π / p`. So many of these largest angles, `q` of them, add up to
less than `2π` exactly when `(p - 2)(q - 2) < 4`: the five cases of the regular solids. -/
theorem around_vertex {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (q : ℝ) * ((p - 2) * Real.pi / p) < 2 * Real.pi ↔ (p - 2) * (q - 2) < 4 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  have e1 : 3 + a - 2 = a + 1 := by omega
  have e2 : 3 + b - 2 = b + 1 := by omega
  have hpos : (0 : ℝ) < ((3 + a : ℕ) : ℝ) := by positivity
  rw [e1, e2, mul_div_assoc', div_lt_iff₀ hpos]
  push_cast
  constructor
  · intro h
    have h2 : (a : ℝ) + b + a * b < 3 := by
      by_contra hc
      push Not at hc
      nlinarith [Real.pi_pos]
    have h3 : ((a + 1) * (b + 1) : ℝ) < 4 := by linarith
    exact_mod_cast h3
  · intro h
    have h3 : ((a + 1) * (b + 1) : ℝ) < 4 := by exact_mod_cast h
    nlinarith [Real.pi_pos]

/-- The three largest angles `π/3`, `π/2`, `3π/5` are smaller than `2π/3`, the bound of Theorem 24.4
for a regular corner with three faces; the angle `2π/3` of the hexagon is not. -/
theorem three_faces : Real.pi / 3 < 2 * Real.pi / 3 ∧ Real.pi / 2 < 2 * Real.pi / 3 ∧
    3 * Real.pi / 5 < 2 * Real.pi / 3 ∧ ((6 : ℝ) - 2) * Real.pi / 6 = 2 * Real.pi / 3 := by
  have := Real.pi_pos
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-! ## 4. Finite groups of motions: the theorem of Bravais -/

section Bravais

/-- Two different points have a "middle": a point `m` that is nearer to every point `z` than the
farther one of the two. -/
def Middles (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ m : X, ∀ z, dist z m < max (dist z x) (dist z y)

/-- In a Euclidean space of any dimension the middle is `(x + y) / 2`, by the law of the
parallelogram. -/
theorem flat_middles (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Middles V := by
  intro x y hxy
  refine ⟨(2⁻¹ : ℝ) • (x + y), fun z => ?_⟩
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have e1 : z - x + (z - y) = (2 : ℝ) • (z - (2⁻¹ : ℝ) • (x + y)) := by module
  have e2 : z - x - (z - y) = y - x := by abel
  have h0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  rw [e1, e2, norm_smul, Real.norm_two] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  by_contra hc
  push Not at hc
  have h1 := (le_max_left _ _).trans hc
  have h2 := (le_max_right _ _).trans hc
  nlinarith [norm_nonneg (z - x), norm_nonneg (z - y), mul_self_le_mul_self (norm_nonneg _) h1,
    mul_self_le_mul_self (norm_nonneg _) h2]

/-- In the hyperbolic plane the middle of `x` and `y` satisfies
`cosh |zx| + cosh |zy| = 2 cosh (|xy| / 2) cosh |zm|`. -/
theorem half_middle (x y : ℍ) : ∃ m : ℍ, ∀ z, Real.cosh (dist z x) + Real.cosh (dist z y) =
    2 * Real.cosh (dist x y / 2) * Real.cosh (dist z m) := by
  obtain ⟨J, h1, h2⟩ := move_segment (dist_up (dist_nonneg (x := x) (y := y))).symm
  set t := dist x y with ht
  refine ⟨J.symm (pt 0 (Real.exp (t / 2)) (Real.exp_pos _)), fun z => ?_⟩
  have k : ∀ w, dist z w = dist (J z) (J w) := fun w => (J.dist_eq _ _).symm
  rw [k x, k y, k (J.symm _), h1, h2, J.apply_symm_apply, cosh_dist', cosh_dist', cosh_dist',
    Real.cosh_eq]
  have hz := (J z).im_pos
  simp only [pt_re, pt_im]
  have e1 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := Real.exp_neg _
  have e3 := Real.exp_pos (t / 2)
  rw [e1, e2]
  field_simp
  ring

theorem half_middles : Middles ℍ := by
  intro x y hxy
  obtain ⟨m, hm⟩ := half_middle x y
  refine ⟨m, fun z => ?_⟩
  by_contra hc
  push Not at hc
  have h1 := (le_max_left _ _).trans hc
  have h2 := (le_max_right _ _).trans hc
  rw [dist_le_iff] at h1 h2
  have h3 : 1 < Real.cosh (dist x y / 2) :=
    Real.one_lt_cosh.mpr (div_pos (dist_pos.mpr hxy) two_pos).ne'
  nlinarith [hm z, Real.one_le_cosh (dist z m)]

/-- **The smallest disc.** In a space with middles, where closed balls are compact, every finite set
of points lies in exactly one ball of the smallest radius: there is exactly one point `c` that
minimizes the distance to the farthest point of the set. -/
theorem smallest_ball {X : Type*} [MetricSpace X] [ProperSpace X] (hX : Middles X) {S : Finset X}
    (hS : S.Nonempty) :
    ∃! c : X, ∀ x, S.sup' hS (fun p => dist p c) ≤ S.sup' hS (fun p => dist p x) := by
  set r : X → ℝ := fun x => S.sup' hS fun p => dist p x with hr
  have hc : Continuous r :=
    Continuous.finset_sup'_apply hS fun p _ => continuous_const.dist continuous_id
  obtain ⟨p₀, hp₀⟩ := id hS
  have far : ∀ x, dist p₀ x ≤ r x := fun x => Finset.le_sup' (fun p => dist p x) hp₀
  obtain ⟨c, hcB, hcm⟩ := (isCompact_closedBall p₀ (r p₀)).exists_isMinOn
    ⟨p₀, Metric.mem_closedBall_self ((dist_nonneg).trans (far p₀))⟩ hc.continuousOn
  have hmin : ∀ x, r c ≤ r x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall p₀ (r p₀)
    · exact hcm hx
    · rw [Metric.mem_closedBall, not_le, dist_comm] at hx
      exact (hcm (Metric.mem_closedBall_self ((dist_nonneg).trans (far p₀)))).trans
        (hx.le.trans (far x))
  refine ⟨c, hmin, fun c' hc' => ?_⟩
  by_contra hne
  obtain ⟨m, hm⟩ := hX c' c hne
  have : r m < r c := by
    rw [hr]
    refine (Finset.sup'_lt_iff hS).mpr fun p hp => (hm p).trans_le (max_le ?_ ?_)
    · exact (Finset.le_sup' (fun p => dist p c') hp).trans (hc' c)
    · exact Finset.le_sup' (fun p => dist p c) hp
  exact absurd (hmin m) (not_le.mpr this)

/-- **The theorem of Bravais** (Theorem 24.1) for a space with middles: a group of isometries for
which some point has only finitely many images (a finite group, for example) keeps a point, the
centre of the smallest ball that contains these images. -/
theorem bravais_of_middles {X : Type*} [MetricSpace X] [ProperSpace X] (hX : Middles X)
    {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {x : X}
    (hx : (MulAction.orbit G x).Finite) : ∃ c : X, ∀ g : G, g • c = c := by
  classical
  set S := hx.toFinset with hSdef
  have hS : S.Nonempty :=
    ⟨x, by rw [hSdef, Set.Finite.mem_toFinset]; exact MulAction.mem_orbit_self x⟩
  obtain ⟨c, hc, hu⟩ := smallest_ball hX hS
  have mem : ∀ (g : G) {p : X}, p ∈ S → g • p ∈ S := fun g p hp => by
    rw [hSdef, Set.Finite.mem_toFinset] at hp ⊢
    exact (MulAction.orbit_eq_iff.mpr hp) ▸ MulAction.mem_orbit p g
  have le : ∀ (g : G) (y : X),
      S.sup' hS (fun p => dist p (g • y)) ≤ S.sup' hS fun p => dist p y := by
    intro g y
    refine Finset.sup'_le hS _ fun p hp => ?_
    have : dist p (g • y) = dist (g⁻¹ • p) y := by rw [← dist_smul g (g⁻¹ • p) y, smul_inv_smul]
    rw [this]
    exact Finset.le_sup' (fun p => dist p y) (mem g⁻¹ hp)
  exact ⟨c, fun g => hu _ fun y => (le g c).trans (hc y)⟩

theorem Middles.seen {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ᵈ Y) (h : Middles X) :
    Middles Y := by
  intro x y hxy
  obtain ⟨m, hm⟩ := h (e.symm x) (e.symm y) fun k => hxy (e.symm.injective k)
  refine ⟨e m, fun z => ?_⟩
  have k : ∀ w, dist z w = Dilation.ratio e * dist (e.symm z) (e.symm w) := fun w => by
    rw [← Dilation.dist_eq e, e.apply_symm_apply, e.apply_symm_apply]
  have k' : dist z (e m) = Dilation.ratio e * dist (e.symm z) m := by
    rw [← Dilation.dist_eq e, e.apply_symm_apply]
  have hr : (0 : ℝ) < Dilation.ratio e :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Dilation.ratio_ne_zero e))
  rw [k x, k y, k', ← mul_max_of_nonneg _ _ hr.le]
  exact mul_lt_mul_of_pos_left (hm _) hr

/-- In an absolute plane closed discs are compact. -/
theorem proper (X : Type*) [MetricSpace X] [AbsolutePlane X] : ProperSpace X := by
  rcases AbsolutePlane.similar (X := X) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (Dilation.antilipschitzWith e.symm).properSpace (Dilation.lipschitzWith e.symm).continuous
      e.symm.surjective
  · exact (Dilation.antilipschitzWith e.symm).properSpace (Dilation.lipschitzWith e.symm).continuous
      e.symm.surjective

theorem middles (X : Type*) [MetricSpace X] [AbsolutePlane X] : Middles X := by
  rcases AbsolutePlane.similar (X := X) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (flat_middles ℂ).seen e.symm
  · exact half_middles.seen e.symm

/-- **The theorem of Bravais in every absolute plane** (Theorem 24.1): a group of isometries for
which some point has finitely many images keeps a point. -/
theorem bravais (X : Type*) [MetricSpace X] [AbsolutePlane X] {G : Type*} [Group G] [MulAction G X]
    [IsIsometricSMul G X] {x : X} (hx : (MulAction.orbit G x).Finite) :
    ∃ c : X, ∀ g : G, g • c = c :=
  haveI := proper X
  bravais_of_middles (middles X) hx

/-- A finite group of isometries of an absolute plane keeps a point. -/
theorem bravais_finite (X : Type*) [MetricSpace X] [AbsolutePlane X] [Nonempty X] {G : Type*}
    [Group G] [Finite G] [MulAction G X] [IsIsometricSMul G X] : ∃ c : X, ∀ g : G, g • c = c :=
  bravais X (x := Classical.arbitrary X) (Set.finite_range _)

/-- **The theorem of Bravais in Euclid's space of any dimension.** -/
theorem bravais_flat (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : Type*} [Group G] [MulAction G V] [IsIsometricSMul G V] {x : V}
    (hx : (MulAction.orbit G x).Finite) : ∃ c : V, ∀ g : G, g • c = c :=
  haveI := FiniteDimensional.proper ℝ V
  bravais_of_middles (flat_middles V) hx

end Bravais

/-! ## 5. The angle of parallelism in the half-plane -/

/-- **The angle of parallelism in the half-plane** (§25). Let `a` be the unit half-circle and
`A = e^d i`, the point at the distance `d` from it on the perpendicular `Re z = 0`. The line through
`A` with the centre `c` on the real axis meets `a` exactly when `cos θ > tanh d`, where
`cos θ = |c| / √(c² + e^{2d})` is the cosine of its angle with the perpendicular at `A`. So the
boundary rays make the angle `Π(d)` with `cos Π(d) = tanh d`, which is not a right angle. -/
theorem half_parallels {d : ℝ} (hd : 0 < d) (c : ℝ) :
    (∃ z : ℍ, z.re ^ 2 + z.im ^ 2 = 1 ∧ (z.re - c) ^ 2 + z.im ^ 2 = c ^ 2 + Real.exp d ^ 2) ↔
      Real.tanh d < |c| / √(c ^ 2 + Real.exp d ^ 2) := by
  set E := Real.exp d with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr hd
  have hE2 : 1 < E ^ 2 := by nlinarith
  have hs0 : 0 < c ^ 2 + E ^ 2 := by positivity
  set s := √(c ^ 2 + E ^ 2) with hs
  have hs2 : s ^ 2 = c ^ 2 + E ^ 2 := Real.sq_sqrt hs0.le
  have hspos : 0 < s := Real.sqrt_pos.mpr hs0
  have ht : Real.tanh d = (E ^ 2 - 1) / (E ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, ← hE]
    field_simp
  have key : (E ^ 2 - 1) * s < |c| * (E ^ 2 + 1) ↔ E ^ 2 - 1 < 2 * |c| := by
    have h1 : 0 ≤ (E ^ 2 - 1) * s := by nlinarith
    have h2 : 0 ≤ |c| * (E ^ 2 + 1) := by positivity
    rw [← pow_lt_pow_iff_left₀ h1 h2 two_ne_zero, mul_pow, mul_pow, hs2, sq_abs]
    have e : c ^ 2 * (E ^ 2 + 1) ^ 2 - (E ^ 2 - 1) ^ 2 * (c ^ 2 + E ^ 2) =
        E ^ 2 * (4 * c ^ 2 - (E ^ 2 - 1) ^ 2) := by ring
    have hE0 : 0 < E ^ 2 := by positivity
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have h6 : 4 * c ^ 2 ≤ (E ^ 2 - 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hc 2
        rw [mul_pow, sq_abs] at this
        linarith
      nlinarith [mul_nonneg hE0.le (sub_nonneg.mpr h6)]
    · intro h
      have h6 : (E ^ 2 - 1) ^ 2 < 4 * c ^ 2 := by
        have := sq_lt_sq' (by linarith) h
        rw [mul_pow, sq_abs] at this
        linarith
      nlinarith [mul_pos hE0 (sub_pos.mpr h6)]
  rw [ht, div_lt_div_iff₀ (by positivity) hspos, key]
  constructor
  · rintro ⟨z, h1, h2⟩
    have hy := z.im_pos
    have e : 2 * c * z.re = 1 - E ^ 2 := by linear_combination h1 - h2
    have hx : z.re ^ 2 < 1 := by nlinarith
    have : (E ^ 2 - 1) ^ 2 < (2 * |c|) ^ 2 := by
      have e2 : (E ^ 2 - 1) ^ 2 = 4 * c ^ 2 * z.re ^ 2 := by
        linear_combination ((E ^ 2 - 1) - 2 * c * z.re) * e
      have hc : 0 < c ^ 2 := by
        rcases eq_or_ne c 0 with rfl | hc
        · rw [mul_zero, zero_mul] at e
          linarith
        · positivity
      rw [e2, mul_pow, sq_abs]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · intro h
    have hc : c ≠ 0 := by
      rintro rfl
      rw [abs_zero, mul_zero] at h
      linarith
    set x := (1 - E ^ 2) / (2 * c) with hx
    have hx2 : x ^ 2 < 1 := by
      rw [hx, div_pow, div_lt_one (by positivity)]
      have : (E ^ 2 - 1) ^ 2 < (2 * |c|) ^ 2 := sq_lt_sq' (by linarith) h
      rw [mul_pow, sq_abs] at this
      linear_combination this
    have hy : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
    refine ⟨pt x _ hy, ?_, ?_⟩
    · rw [pt_re, pt_im, Real.sq_sqrt (by linarith)]
      ring
    · rw [pt_re, pt_im, Real.sq_sqrt (by linarith)]
      have : 2 * c * x = 1 - E ^ 2 := by rw [hx]; field_simp
      linear_combination -this

/-- The same boundary in the words of the centre: the lines through `e^d i` that miss the unit
half-circle are those with `|c| ≤ e^d sinh d`, and the two boundary ones end at `-1` and at `1`. -/
theorem half_boundary (d : ℝ) : (Real.exp d * Real.sinh d + 1) ^ 2 =
    (Real.exp d * Real.sinh d) ^ 2 + Real.exp d ^ 2 ∧
      Real.exp d * Real.sinh d / (Real.exp d * Real.cosh d) = Real.tanh d := by
  have h := Real.exp_pos d
  refine ⟨?_, ?_⟩
  · rw [Real.sinh_eq, Real.exp_neg]
    field_simp
    ring
  · rw [Real.tanh_eq_sinh_div_cosh, mul_div_mul_left _ _ h.ne']

/-! ## 6. Similarity, circles and inversion -/

section Circles

open EuclideanGeometry
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Pythagoras by the altitude** (Theorem 27.8). In a triangle with a right angle at `A` let `D`
be the foot of the altitude on `BC`. Then `AB² = BC · BD`, `AC² = BC · CD`, so `AB² + AC² = BC²`,
and `AD² = BD · CD`. -/
theorem altitude {A B C D : V} (hA : ⟪B - A, C - A⟫ = 0) (hBC : B ≠ C) {t : ℝ}
    (hD : D = B + t • (C - B)) (hAD : ⟪D - A, C - B⟫ = 0) :
    dist A B ^ 2 = dist B C * dist B D ∧ dist A C ^ 2 = dist B C * dist C D ∧
      dist A B ^ 2 + dist A C ^ 2 = dist B C ^ 2 ∧ dist A D ^ 2 = dist B D * dist C D := by
  set b := B - A with hb
  set c := C - A with hc
  have e1 : C - B = c - b := by rw [hb, hc]; abel
  have e2 : D - A = b + t • (c - b) := by rw [hD, e1, hb]; abel
  have hw : ‖c - b‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm, hA]
    ring
  have hw0 : 0 < ‖c - b‖ := by
    rw [← e1]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hBC.symm)
  have ht : t * ‖c - b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [e2, e1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_sub_right, hA, real_inner_self_eq_norm_sq] at hAD
    linarith
  have ht0 : 0 ≤ t := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg ‖b‖, pow_pos hw0 2]
  have ht1 : t ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg ‖c‖, pow_pos hw0 2]
  have dAB : dist A B = ‖b‖ := by rw [dist_comm, dist_eq_norm]
  have dAC : dist A C = ‖c‖ := by rw [dist_comm, dist_eq_norm]
  have dBC : dist B C = ‖c - b‖ := by rw [dist_comm, dist_eq_norm, e1]
  have dBD : dist B D = t * ‖c - b‖ := by
    rw [dist_comm, dist_eq_norm, hD, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, e1]
  have dCD : dist C D = (1 - t) * ‖c - b‖ := by
    have : C - D = (1 - t) • (c - b) := by
      rw [hD, ← e1]
      module
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]
  have dAD : dist A D ^ 2 = ‖b‖ ^ 2 + 2 * t * ⟪b, c - b⟫ + t ^ 2 * ‖c - b‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm, e2, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hin : ⟪b, c - b⟫ = -‖b‖ ^ 2 := by
    rw [inner_sub_right, hA, real_inner_self_eq_norm_sq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dAB, dBC, dBD]
    linear_combination -ht
  · rw [dAC, dBC, dCD]
    linear_combination ht - hw
  · rw [dAB, dAC, dBC, hw]
  · rw [dAD, hin, dBD, dCD]
    linear_combination (2 * t - 1) * ht

/-- The triangle `3, 4, 5`: the altitude cuts the hypotenuse into `9/5` and `16/5` and is `12/5`. -/
theorem altitude_example : (3 : ℝ) ^ 2 / 5 = 1.8 ∧ (4 : ℝ) ^ 2 / 5 = 3.2 ∧ (1.8 : ℝ) + 3.2 = 5 ∧
    √(1.8 * 3.2) = 2.4 ∧ (3 * 4 : ℝ) / 5 = 2.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [show (1.8 : ℝ) * 3.2 = 2.4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **The power of a point** (Theorem 28.3): on every line through `P`, in the direction of a unit
vector `u`, the two places `t₁`, `t₂` of the circle satisfy `t₁ t₂ = PO² - r²`; and for a point of
tangency `T`, `PT² = PO² - r²`. -/
theorem power_of_point {O P u : V} (hu : ‖u‖ = 1) {r t₁ t₂ : ℝ} (h12 : t₁ ≠ t₂)
    (h1 : dist (P + t₁ • u) O = r) (h2 : dist (P + t₂ • u) O = r) :
    t₁ * t₂ = dist P O ^ 2 - r ^ 2 := by
  have e : ∀ t : ℝ, dist (P + t • u) O ^ 2 = dist P O ^ 2 + 2 * t * ⟪P - O, u⟫ + t ^ 2 := by
    intro t
    rw [dist_eq_norm, dist_eq_norm, show P + t • u - O = (P - O) + t • u by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have e1 := e t₁
  have e2 := e t₂
  rw [h1] at e1
  rw [h2] at e2
  have k : t₁ + t₂ + 2 * ⟪P - O, u⟫ = 0 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr h12) ?_
    linear_combination e2 - e1
  linear_combination t₁ * k + e1

theorem tangent_length {O P T : V} {r : ℝ} (hT : dist T O = r) (hr : ⟪T - O, P - T⟫ = 0) :
    dist P T ^ 2 = dist P O ^ 2 - r ^ 2 := by
  rw [← hT, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show P - O = (T - O) + (P - T) by abel, norm_add_sq_real, hr]
  ring

theorem inversion_eq (O P : V) (r : ℝ) :
    inversion O r P = (r / dist P O) ^ 2 • (P - O) + O := rfl

/-- **Theorem 28.6**: two inversions in concentric circles compose to the homothety with the
coefficient `(r'/r)²`. -/
theorem concentric {O P : V} {r r' : ℝ} (hr : r ≠ 0) :
    inversion O r' (inversion O r P) = (r' / r) ^ 2 • (P - O) + O := by
  by_cases hP : P = O
  · subst hP
    simp
  have h0 : dist P O ≠ 0 := dist_ne_zero.mpr hP
  rw [inversion_eq O (inversion O r P), dist_inversion_center, inversion_eq O P,
    add_sub_cancel_right, smul_smul]
  congr 2
  field_simp

/-- **Theorem 28.7**: a line (a hyperplane) at the distance `h` from `O` goes to the circle (the
sphere) through `O` whose diameter is `r² / h`. -/
theorem line_to_circle {O e X : V} (he : ‖e‖ = 1) {h r : ℝ} (hh : 0 < h) (hX : ⟪X - O, e⟫ = h) :
    dist (inversion O r X) ((r ^ 2 / (2 * h)) • e + O) = r ^ 2 / (2 * h) := by
  have hne : X - O ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at hX
    linarith
  have hd : dist X O ≠ 0 := dist_ne_zero.mpr (sub_ne_zero.mp hne)
  have hR : 0 ≤ r ^ 2 / (2 * h) := by positivity
  rw [← sq_eq_sq₀ dist_nonneg hR, dist_eq_norm, inversion_eq, add_sub_add_right_eq_sub,
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hX, norm_smul, norm_smul, he,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, sq_abs, sq_abs, ← dist_eq_norm]
  field_simp
  ring

/-- The example of the text: `r = 6` and a line at the distance `4` give a circle of diameter `9`.
-/
theorem line_to_circle_example : (6 : ℝ) ^ 2 / 4 = 9 ∧ (6 : ℝ) ^ 2 / (2 * 4) = 9 / 2 := by
  norm_num

/-- **Circles to circles** (Theorem 28.8): the circle with the centre `c` and the radius `ρ`, not
through `O`, goes to the circle with the centre `O + (r² / p) (c - O)` and the radius `r² ρ / |p|`,
where `p = |c - O|² - ρ²` is the power of `O`. -/
theorem circle_to_circle {O c X : V} {r ρ : ℝ} (hρ : 0 < ρ) (hp : dist c O ^ 2 - ρ ^ 2 ≠ 0)
    (hX : dist X c = ρ) :
    dist (inversion O r X) ((r ^ 2 / (dist c O ^ 2 - ρ ^ 2)) • (c - O) + O) =
      r ^ 2 * ρ / |dist c O ^ 2 - ρ ^ 2| := by
  set p := dist c O ^ 2 - ρ ^ 2 with hpdef
  have hXO : X ≠ O := by
    rintro rfl
    exact hp (by rw [hpdef, dist_comm c, hX, sub_self])
  have hd : dist X O ≠ 0 := dist_ne_zero.mpr hXO
  -- the inner product from the equation of the circle
  have hin : 2 * ⟪X - O, c - O⟫ = dist X O ^ 2 + p := by
    have : ρ ^ 2 = dist X O ^ 2 - 2 * ⟪X - O, c - O⟫ + dist c O ^ 2 := by
      rw [← hX, dist_eq_norm, dist_eq_norm, dist_eq_norm, ← norm_sub_sq_real]
      congr 2
      abel
    rw [hpdef]
    linarith
  have hR : 0 ≤ r ^ 2 * ρ / |p| := by positivity
  rw [← sq_eq_sq₀ dist_nonneg hR, dist_eq_norm, inversion_eq, add_sub_add_right_eq_sub,
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ← dist_eq_norm,
    ← dist_eq_norm, div_pow (r ^ 2 * ρ) |p| 2, sq_abs]
  have hc : dist c O ^ 2 = p + ρ ^ 2 := by rw [hpdef]; ring
  rw [hc]
  have h2 : ⟪X - O, c - O⟫ = (dist X O ^ 2 + p) / 2 := by linarith
  rw [h2]
  field_simp
  ring

/-- A circle orthogonal to the circle of inversion, `|c - O|² = r² + ρ²`, is mapped onto itself. -/
theorem orthogonal_circle {O c X : V} {r ρ : ℝ} (hr : r ≠ 0) (hρ : 0 < ρ)
    (h : dist c O ^ 2 = r ^ 2 + ρ ^ 2) (hX : dist X c = ρ) : dist (inversion O r X) c = ρ := by
  have hp : dist c O ^ 2 - ρ ^ 2 = r ^ 2 := by rw [h]; ring
  have hr2 : 0 < r ^ 2 := by positivity
  have := circle_to_circle (O := O) (r := r) hρ (by rw [hp]; exact hr2.ne') hX
  rw [hp, div_self hr2.ne', one_smul, sub_add_cancel, abs_of_pos hr2, mul_div_assoc] at this
  rw [this]
  field_simp

/-- The number of two circles that inversion keeps: `(r₁² + r₂² - d²) / (2 r₁ r₂)`, where `d` is the
distance of the centres. -/
noncomputable def pairNumber (c₁ c₂ : V) (r₁ r₂ : ℝ) : ℝ :=
  (r₁ ^ 2 + r₂ ^ 2 - dist c₁ c₂ ^ 2) / (2 * r₁ * r₂)

omit [InnerProductSpace ℝ V] in
/-- For concentric circles it is the hyperbolic cosine of the inversive distance `ln (R₂ / R₁)`. -/
theorem pairNumber_concentric (c : V) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h2 : 0 < R₂) :
    pairNumber c c R₁ R₂ = Real.cosh (Real.log (R₂ / R₁)) := by
  rw [pairNumber, dist_self, Real.cosh_log (by positivity)]
  field_simp
  ring

/-- **The inversive distance does not depend on the inversion** (pp. 231–232): the images of two
circles have the same number, up to the sign, which tells whether `O` is inside exactly one of
them. -/
theorem pairNumber_inversion {O c₁ c₂ : V} {r ρ₁ ρ₂ : ℝ} (hr : r ≠ 0) (h1 : 0 < ρ₁) (h2 : 0 < ρ₂)
    (hp1 : dist c₁ O ^ 2 - ρ₁ ^ 2 ≠ 0) (hp2 : dist c₂ O ^ 2 - ρ₂ ^ 2 ≠ 0) :
    |pairNumber ((r ^ 2 / (dist c₁ O ^ 2 - ρ₁ ^ 2)) • (c₁ - O) + O)
        ((r ^ 2 / (dist c₂ O ^ 2 - ρ₂ ^ 2)) • (c₂ - O) + O)
        (r ^ 2 * ρ₁ / |dist c₁ O ^ 2 - ρ₁ ^ 2|) (r ^ 2 * ρ₂ / |dist c₂ O ^ 2 - ρ₂ ^ 2|)| =
      |pairNumber c₁ c₂ ρ₁ ρ₂| := by
  set p := dist c₁ O ^ 2 - ρ₁ ^ 2 with hp
  set q := dist c₂ O ^ 2 - ρ₂ ^ 2 with hq
  have hin : dist c₁ c₂ ^ 2 = dist c₁ O ^ 2 - 2 * ⟪c₁ - O, c₂ - O⟫ + dist c₂ O ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← norm_sub_sq_real]
    congr 2
    abel
  have e1 : dist c₁ O ^ 2 = p + ρ₁ ^ 2 := by rw [hp]; ring
  have e2 : dist c₂ O ^ 2 = q + ρ₂ ^ 2 := by rw [hq]; ring
  have hD : dist ((r ^ 2 / p) • (c₁ - O) + O) ((r ^ 2 / q) • (c₂ - O) + O) ^ 2 =
      (r ^ 2 / p) ^ 2 * (p + ρ₁ ^ 2) - 2 * (r ^ 2 / p) * (r ^ 2 / q) * ⟪c₁ - O, c₂ - O⟫ +
        (r ^ 2 / q) ^ 2 * (q + ρ₂ ^ 2) := by
    rw [dist_eq_norm, add_sub_add_right_eq_sub, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, ← dist_eq_norm, ← dist_eq_norm, e1, e2]
    ring
  have hP : 0 < |p| := abs_pos.mpr hp1
  have hQ : 0 < |q| := abs_pos.mpr hp2
  have sP : |p| ^ 2 = p ^ 2 := sq_abs p
  have sQ : |q| ^ 2 = q ^ 2 := sq_abs q
  have hr2 : 0 < r ^ 2 := by positivity
  have key : pairNumber ((r ^ 2 / p) • (c₁ - O) + O) ((r ^ 2 / q) • (c₂ - O) + O)
      (r ^ 2 * ρ₁ / |p|) (r ^ 2 * ρ₂ / |q|) = |p| * |q| / (p * q) * pairNumber c₁ c₂ ρ₁ ρ₂ := by
    rw [pairNumber, pairNumber, hD, hin, e1, e2, div_pow, div_pow, sP, sQ]
    field_simp
    ring
  rw [key, abs_mul, abs_div, abs_mul, abs_mul, abs_abs, abs_abs, div_self (mul_pos hP hQ).ne',
    one_mul]

/-- The inversive distance adds along a pencil. -/
theorem inversive_adds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (b / a) + Real.log (c / b) = Real.log (c / a) := by
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' ha.ne']
  ring

/-- **Heron's formula** (Exercise 2 of §29). The area of the triangle with the sides `u`, `v` is
`½ √(|u|² |v|² - ⟪u, v⟫²)`; with `a = |u - v|`, `b = |u|`, `c = |v|` and `s = (a + b + c) / 2` it is
`√(s (s - a) (s - b) (s - c))`. -/
theorem heron (u v : V) {a b c s : ℝ} (ha : a = ‖u - v‖) (hb : b = ‖u‖) (hc : c = ‖v‖)
    (hs : s = (a + b + c) / 2) :
    √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) / 2 = √(s * (s - a) * (s - b) * (s - c)) := by
  have h : a ^ 2 = b ^ 2 - 2 * ⟪u, v⟫ + c ^ 2 := by rw [ha, hb, hc, norm_sub_sq_real]
  have h2 : ⟪u, v⟫ = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by linarith
  have e : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = 2 ^ 2 * (s * (s - a) * (s - b) * (s - c)) := by
    rw [h2, ← hb, ← hc, hs]
    ring
  rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  ring

/-- The triangle `13, 14, 15`: the area is `84`, and the altitude to the side `14` is `12`. -/
theorem heron_example : √(21 * (21 - 13) * (21 - 14) * (21 - 15)) = (84 : ℝ) ∧
    (5 : ℝ) ^ 2 + 12 ^ 2 = 13 ^ 2 ∧ (9 : ℝ) ^ 2 + 12 ^ 2 = 15 ^ 2 ∧ (5 : ℝ) + 9 = 14 ∧
      (14 : ℝ) * 12 / 2 = 84 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [show (21 : ℝ) * (21 - 13) * (21 - 14) * (21 - 15) = 84 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

end Circles

/-- **Why Euclid's first proposition needs continuity**: in the rational plane the circles
`x² + y² = 1` and `(x - 1)² + y² = 1` have no common point. -/
theorem rational_circles : ¬∃ x y : ℚ, x ^ 2 + y ^ 2 = 1 ∧ (x - 1) ^ 2 + y ^ 2 = 1 := by
  rintro ⟨x, y, h1, h2⟩
  have hx : x = 1 / 2 := by linarith
  have hy : (2 * y) ^ 2 = 3 := by
    rw [hx] at h1
    linarith
  have h3 : Irrational (√3) := Nat.Prime.irrational_sqrt (by norm_num)
  refine h3 ⟨|2 * y|, ?_⟩
  have : ((2 * y : ℚ) : ℝ) ^ 2 = 3 := by exact_mod_cast hy
  rw [Rat.cast_abs, ← this, Real.sqrt_sq_eq_abs]

/-- In the real plane they meet, at the third vertex of the equilateral triangle. -/
theorem real_circles :
    (1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 ∧ ((1 / 2 : ℝ) - 1) ^ 2 + (√3 / 2) ^ 2 = 1 := by
  have h : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> (rw [div_pow √3 2 2, h]; norm_num)

end Absolute
