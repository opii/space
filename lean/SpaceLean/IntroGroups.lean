/-
Groups, rings and fields: symmetry and arithmetic
(lesson `groups_rings_fields`).

The file follows the lesson, statement by statement.

* Equivalence relations and partitions, residues modulo `n`, maps that are
  well defined and one that is not, the circle as `ℝ / ℤ` and the torus as
  `ℝ² / ℤ²`.
* Groups: the axioms, the two mirrors of a square and the eight words they
  generate, all motions of the square and of the regular polygon, two
  mirrors at the angle of one radian, every finite group of motions of the
  plane (Leonardo's theorem), cosets and Lagrange's theorem, the sign of a
  permutation.
* Homomorphisms: kernel, image, normal subgroups, the first isomorphism
  theorem, and five examples; every motion of the plane is a product of at
  most three mirrors, and the parity of their number is a homomorphism.
* Actions: orbit and stabilizer, the 24 rotations of the cube, which are the
  permutations of its four diagonals.
* Rings and fields: residues modulo a prime, polynomials and their zeros,
  the complex numbers, the roots of unity.

The plane is `ℂ`: the point `(x, y)` is `⟨x, y⟩`, that is `x + i y`.
-/
import Mathlib
import SpaceLean.Reflections

namespace IntroGroups

/-! ## Equal up to: relations and quotients -/

/-- The definition of an equivalence relation: the three properties. -/
theorem relation_axioms {X : Type*} (r : X → X → Prop) :
    Equivalence r ↔ (∀ x, r x x) ∧ (∀ x y, r x y → r y x) ∧
      ∀ x y z, r x y → r y z → r x z :=
  ⟨fun h => ⟨h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2 _ _, h3 _ _ _⟩⟩

/-- **A relation cuts the set into classes.** Two points have the same class
exactly when they are related, and two classes are equal or have no common
point. -/
theorem classes_partition {X : Type*} (r : Setoid X) (x y : X) :
    ({z | r x z} = {z | r y z} ↔ r x y) ∧
      ({z | r x z} = {z | r y z} ∨ {z | r x z} ∩ {z | r y z} = ∅) := by
  have h : ∀ {x y}, r x y → {z | r x z} = {z | r y z} := by
    intro x y hxy
    ext z
    exact ⟨fun h => r.trans (r.symm hxy) h, fun h => r.trans hxy h⟩
  refine ⟨⟨fun e => ?_, h⟩, ?_⟩
  · have : y ∈ {z | r y z} := r.refl y
    rw [← e] at this
    exact this
  · by_cases hxy : r x y
    · exact Or.inl (h hxy)
    · refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr ?_)
      exact fun z ⟨hz, hz'⟩ => hxy (r.trans hz (r.symm hz'))

/-- **And the classes give the relation back.** Every partition of `X` is the
set of classes of exactly one equivalence relation. -/
theorem partition_relation {X : Type*} (c : Set (Set X))
    (hc : Setoid.IsPartition c) : ∃! r : Setoid X, r.classes = c := by
  refine ⟨Setoid.mkClasses c hc.2, Setoid.classes_mkClasses c hc, ?_⟩
  rintro r rfl
  exact (Setoid.mkClasses_classes r).symm

/-- **Residues.** Congruence modulo `n`, that is `n ∣ a - b`, is an
equivalence relation, and every integer is congruent to exactly one of the
numbers `0, …, n - 1`. The quotient `ℤ / n` has `n` elements. -/
theorem residue_classes (n : ℕ) (hn : 0 < n) :
    (Equivalence fun a b : ℤ => (n : ℤ) ∣ a - b) ∧
      (∀ a : ℤ, ∃! r : ℤ, (0 ≤ r ∧ r < n) ∧ (n : ℤ) ∣ a - r) ∧
      (∀ a b : ℤ, (a : ZMod n) = b ↔ (n : ℤ) ∣ a - b) ∧
      Nat.card (ZMod n) = n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨⟨fun a => by simp, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩,
    fun a => ⟨a % n, ⟨⟨Int.emod_nonneg a hn'.ne', Int.emod_lt_of_pos a hn'⟩,
      Int.dvd_self_sub_emod⟩, ?_⟩, fun a b => ?_, Nat.card_zmod n⟩
  · rw [← neg_sub]
    exact h.neg_right
  · have := dvd_add h h'
    rwa [sub_add_sub_cancel] at this
  · rintro r ⟨⟨h0, h1⟩, hr⟩
    have e : r % n = a % n := Int.modEq_iff_dvd.mpr hr
    rw [← e, Int.emod_eq_of_lt h0 h1]
  · rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Well defined.** The formula `F [x] = f x` defines a map on the classes
exactly when related points have the same value. -/
theorem well_defined_iff {X Y : Type*} (r : Setoid X) (f : X → Y) :
    (∃ F : Quotient r → Y, ∀ x, F ⟦x⟧ = f x) ↔
      ∀ x y, r x y → f x = f y := by
  constructor
  · rintro ⟨F, hF⟩ x y h
    rw [← hF, ← hF, Quotient.sound h]
  · exact fun h => ⟨Quotient.lift f h, fun _ => rfl⟩

/-- The sum and the product of two classes modulo `n` do not depend on the
representatives: the two formulas with `a + k n` and `b + l n`, and what
they give. -/
theorem sum_product_well_defined (n a b : ℤ) :
    (∀ k l : ℤ, (a + k * n) + (b + l * n) = a + b + (k + l) * n ∧
      (a + k * n) * (b + l * n) =
        a * b + (a * l + b * k + k * l * n) * n) ∧
      ∀ a' b', a' ≡ a [ZMOD n] → b' ≡ b [ZMOD n] →
        a' + b' ≡ a + b [ZMOD n] ∧ a' * b' ≡ a * b [ZMOD n] :=
  ⟨fun k l => ⟨by ring, by ring⟩, fun _ _ ha hb => ⟨ha.add hb, ha.mul hb⟩⟩

/-- **Not well defined.** No function on `ℤ / 3` sends the class of `k` to
the class of `2 ^ k` for every `k`: `0` and `3` are one class, `1` and `8`
are two. -/
theorem power_not_well_defined :
    ¬ ∃ f : ZMod 3 → ZMod 3, ∀ k : ℕ, f k = 2 ^ k := by
  rintro ⟨f, hf⟩
  have h0 := hf 0
  have h3 := hf 3
  have e : ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by decide
  rw [e, h0] at h3
  exact absurd h3 (by decide)

/-- **Casting out nines.** A number is congruent to the sum of its decimal
digits modulo `9`. -/
theorem casting_out_nines (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 9] :=
  Nat.modEq_nine_digits_sum n

/-- The worked example: `4321 · 56 = 241976`; the digit sums are `10`, `11`
and `29`, that is `1`, `2` and `2` modulo `9`. The wrong answer `241967`
passes the same test. -/
theorem nines_example :
    4321 * 56 = 241976 ∧ (Nat.digits 10 4321).sum = 10 ∧
      (Nat.digits 10 56).sum = 11 ∧ (Nat.digits 10 241976).sum = 29 ∧
      (10 % 9) * (11 % 9) % 9 = 29 % 9 ∧
      (Nat.digits 10 241967).sum = 29 := by
  norm_num

/-- Two real numbers are related when they differ by an integer. -/
def sameTurn : Setoid ℝ where
  r x y := ∃ k : ℤ, x - y = k
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩, fun {x y} ⟨k, h⟩ => ⟨-k, by push_cast; linarith⟩,
      fun {x y z} ⟨k, h⟩ ⟨l, h'⟩ => ⟨k + l, by push_cast; linarith⟩⟩

section Turns

open Real

private lemma turn_unique {x y : ℝ} (hc : cos (2 * π * x) = cos (2 * π * y))
    (hs : sin (2 * π * x) = sin (2 * π * y)) : ∃ k : ℤ, x - y = k := by
  have h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y) := by
    apply Circle.ext
    apply Complex.ext
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, hc]
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im, hs]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  refine ⟨m, ?_⟩
  apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity)
  linarith

private lemma turn_exists {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ x : ℝ, cos (2 * π * x) = u ∧ sin (2 * π * x) = v := by
  have hn : ‖(⟨u, v⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [h]
  have hz : (⟨u, v⟩ : ℂ) ≠ 0 := by
    rintro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨Complex.arg ⟨u, v⟩ / (2 * π), ?_⟩
  rw [mul_div_cancel₀ _ (show (2 * π) ≠ 0 by positivity)]
  exact ⟨by rw [Complex.cos_arg hz, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

private lemma turn_period {x y : ℝ} (h : ∃ k : ℤ, x - y = k) :
    cos (2 * π * x) = cos (2 * π * y) ∧
      sin (2 * π * x) = sin (2 * π * y) := by
  obtain ⟨k, h⟩ := h
  have e : 2 * π * x = 2 * π * y + k * (2 * π) := by
    rw [← h]; ring
  simp only [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, and_self]

/-- **The circle is `ℝ / ℤ`.** The map `[x] ↦ (cos 2πx, sin 2πx)` is well
defined on the classes, one-to-one, and its image is the circle. -/
theorem circle_quotient : ∃ F : Quotient sameTurn → ℝ × ℝ,
    (∀ x, F (Quotient.mk _ x) = (cos (2 * π * x), sin (2 * π * x))) ∧
      Function.Injective F ∧ Set.range F = {p | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  refine ⟨Quotient.lift (fun x => (cos (2 * π * x), sin (2 * π * x)))
    fun x y h => Prod.ext (turn_period h).1 (turn_period h).2,
    fun _ => rfl, ?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with | _ x => ?_
    induction q using Quotient.inductionOn with | _ y => ?_
    intro h
    obtain ⟨hc, hs⟩ := Prod.mk.inj h
    exact Quotient.sound (turn_unique hc hs)
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with | _ x => ?_
      exact cos_sq_add_sin_sq _
    · intro h
      obtain ⟨x, hc, hs⟩ := turn_exists h
      exact ⟨Quotient.mk _ x, Prod.ext hc hs⟩

/-- Two points of the plane are related when both coordinates differ by
integers. -/
def sameCell : Setoid (ℝ × ℝ) where
  r p q := (∃ k : ℤ, p.1 - q.1 = k) ∧ ∃ l : ℤ, p.2 - q.2 = l
  iseqv :=
    ⟨fun p => ⟨sameTurn.refl p.1, sameTurn.refl p.2⟩,
      fun h => ⟨sameTurn.symm h.1, sameTurn.symm h.2⟩,
      fun h h' => ⟨sameTurn.trans h.1 h'.1, sameTurn.trans h.2 h'.2⟩⟩

/-- **The torus is `ℝ² / ℤ²`.** The class of `(x, y)` goes to the point with
the angles `2πx` around the axis and `2πy` around the tube of the ring with
the radii `2` and `1`. The map is well defined on the classes, one-to-one, and
its image is the whole surface: the points at the distance `1` from the circle
of radius `2`. -/
theorem torus_quotient : ∃ F : Quotient sameCell → ℝ × ℝ × ℝ,
    (∀ x y, F (Quotient.mk _ (x, y)) =
      ((2 + cos (2 * π * y)) * cos (2 * π * x),
        (2 + cos (2 * π * y)) * sin (2 * π * x), sin (2 * π * y))) ∧
      Function.Injective F ∧
      Set.range F =
        {p | (√(p.1 ^ 2 + p.2.1 ^ 2) - 2) ^ 2 + p.2.2 ^ 2 = 1} := by
  have pos : ∀ t, 0 < 2 + cos t := fun t => by linarith [neg_one_le_cos t]
  have rad : ∀ s t, √(((2 + cos t) * cos s) ^ 2 + ((2 + cos t) * sin s) ^ 2) =
      2 + cos t := by
    intro s t
    rw [← sqrt_sq (pos t).le]
    congr 1
    rw [sqrt_sq (pos t).le]
    linear_combination (2 + cos t) ^ 2 * cos_sq_add_sin_sq s
  refine ⟨Quotient.lift (fun p : ℝ × ℝ =>
      ((2 + cos (2 * π * p.2)) * cos (2 * π * p.1),
        (2 + cos (2 * π * p.2)) * sin (2 * π * p.1), sin (2 * π * p.2))) ?_,
    fun _ _ => rfl, ?_, ?_⟩
  · intro p q h
    obtain ⟨h1, h2⟩ := turn_period h.1
    obtain ⟨h3, h4⟩ := turn_period h.2
    simp only [h1, h2, h3, h4]
  · intro p q
    induction p using Quotient.inductionOn with | _ p => ?_
    induction q using Quotient.inductionOn with | _ q => ?_
    intro h
    obtain ⟨h1, h'⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h'
    have hc : cos (2 * π * p.2) = cos (2 * π * q.2) := by
      have e := rad (2 * π * p.1) (2 * π * p.2)
      rw [h1, h2, rad] at e
      linarith
    rw [hc] at h1 h2
    have h0 := (pos (2 * π * q.2)).ne'
    exact Quotient.sound ⟨turn_unique (mul_left_cancel₀ h0 h1)
      (mul_left_cancel₀ h0 h2), turn_unique hc h3⟩
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with | _ q => ?_
      change (√(((2 + cos (2 * π * q.2)) * cos (2 * π * q.1)) ^ 2 +
        ((2 + cos (2 * π * q.2)) * sin (2 * π * q.1)) ^ 2) - 2) ^ 2 +
          sin (2 * π * q.2) ^ 2 = 1
      rw [rad, add_sub_cancel_left]
      exact cos_sq_add_sin_sq _
    · obtain ⟨X, Y, Z⟩ := p
      intro h
      change (√(X ^ 2 + Y ^ 2) - 2) ^ 2 + Z ^ 2 = 1 at h
      obtain ⟨y, hy, hy'⟩ := turn_exists h
      set ρ := √(X ^ 2 + Y ^ 2) with hρ
      have h0 : 0 < ρ := by
        nlinarith [sq_nonneg Z, sqrt_nonneg (X ^ 2 + Y ^ 2)]
      have h2 : ρ ^ 2 = X ^ 2 + Y ^ 2 := sq_sqrt (by positivity)
      obtain ⟨x, hx, hx'⟩ := turn_exists (u := X / ρ) (v := Y / ρ) (by
        field_simp
        linarith)
      refine ⟨Quotient.mk _ (x, y), ?_⟩
      change ((2 + cos (2 * π * y)) * cos (2 * π * x),
        (2 + cos (2 * π * y)) * sin (2 * π * x), sin (2 * π * y)) = (X, Y, Z)
      rw [hy, hy', hx, hx', add_sub_cancel, mul_div_cancel₀ _ h0.ne',
        mul_div_cancel₀ _ h0.ne']

end Turns

/-- **A segment with glued ends.** Every class has a point in the segment
`[0, 1]`, and two different points of the segment are in the same class only
if they are its two ends. -/
theorem segment_glued : (∀ x : ℝ, ∃ y ∈ Set.Icc (0 : ℝ) 1, sameTurn x y) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x < y →
      (sameTurn x y ↔ x = 0 ∧ y = 1) := by
  constructor
  · intro x
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
      ⌊x⌋, ?_⟩
    rw [Int.fract]
    ring
  · rintro x ⟨hx, -⟩ y ⟨-, hy⟩ hxy
    constructor
    · rintro ⟨k, h⟩
      have h1 : (k : ℝ) < 0 := by linarith
      have h2 : k ≤ -1 := by
        have : k < 0 := by exact_mod_cast h1
        omega
      have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast h2
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨-1, by norm_num⟩

/-! ## Groups -/

/-- The definition of a group: a product `m` that is associative, has a unit
`e` and an inverse for every element, and nothing else. -/
theorem group_axioms {G : Type*} (m : G → G → G) :
    (∃ i : Group G, ∀ g h : G, i.mul g h = m g h) ↔
      (∀ g h k, m (m g h) k = m g (m h k)) ∧
        ∃ e, (∀ g, m e g = g ∧ m g e = g) ∧
          ∀ g, ∃ h, m g h = e ∧ m h g = e := by
  constructor
  · rintro ⟨i, hi⟩
    have h : ∀ g h : G, g * h = m g h := hi
    refine ⟨fun g h' k => by simp only [← h, mul_assoc], 1, fun g => ?_,
      fun g => ⟨g⁻¹, ?_⟩⟩ <;> simp [← h]
  · rintro ⟨h1, e, he, hi⟩
    choose inv hinv using hi
    let _ : Mul G := ⟨m⟩
    let _ : One G := ⟨e⟩
    let _ : Inv G := ⟨inv⟩
    exact ⟨Group.ofLeftAxioms h1 (fun g => (he g).1) (fun g => (hinv g).2),
      fun _ _ => rfl⟩

section Groups

variable {G : Type*} [Group G]

/-- The definition of a subgroup: it contains `e`, and with `g` and `h` also
`g h` and `g⁻¹`. -/
theorem subgroup_axioms (S : Set G) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔
      1 ∈ S ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) ∧ ∀ g ∈ S, g⁻¹ ∈ S := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H.one_mem, fun _ hg _ hh => H.mul_mem hg hh,
      fun _ hg => H.inv_mem hg⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨⟨S, fun hg hh => h2 _ hg _ hh⟩, h1⟩, fun hg => h3 _ hg⟩, rfl⟩

/-- **The order of an element** `g` some power of which is the identity:
`m = orderOf g` is the least `m ≥ 1` with `g ^ m = 1`, and
`1, g, …, g ^ (m - 1)` are a subgroup with `m` elements. -/
theorem order_of_element (g : G) (hg : IsOfFinOrder g) :
    (0 < orderOf g ∧ g ^ orderOf g = 1 ∧
      ∀ m, 0 < m → g ^ m = 1 → orderOf g ≤ m) ∧
      (Subgroup.zpowers g : Set G) = {x | ∃ k < orderOf g, g ^ k = x} ∧
      Nat.card (Subgroup.zpowers g) = orderOf g := by
  refine ⟨⟨hg.orderOf_pos, pow_orderOf_eq_one g,
    fun m hm h => orderOf_le_of_pow_eq_one hm h⟩, ?_, Nat.card_zpowers g⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (hg.mem_powers_iff_mem_zpowers).mpr hx
    exact ⟨k % orderOf g, Nat.mod_lt _ hg.orderOf_pos, by
      rw [pow_mod_orderOf]; exact hk⟩
  · rintro ⟨k, -, rfl⟩
    exact Subgroup.npow_mem_zpowers g k

/-- **The motions of a figure are a group.** Let `S` be a set of points of
the plane. The distance-preserving maps that carry `S` onto itself are a
subgroup of all distance-preserving maps. -/
theorem figure_group (S : Set ℂ) :
    ∃ H : Subgroup (ℂ ≃ᵢ ℂ), ∀ f, f ∈ H ↔ f '' S = S := by
  suffices h : ∃ H : Subgroup (ℂ ≃ᵢ ℂ),
      (H : Set (ℂ ≃ᵢ ℂ)) = {f : ℂ ≃ᵢ ℂ | f '' S = S} by
    obtain ⟨H, hH⟩ := h
    exact ⟨H, fun f => by rw [← SetLike.mem_coe, hH]; rfl⟩
  refine (subgroup_axioms _).mpr ⟨Set.image_id S, ?_, ?_⟩
  · intro f hf g hg
    have h : ⇑(f * g) = f ∘ g := rfl
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [h, Set.image_comp, hg, hf]
  · intro f hf
    have h : ⇑(f⁻¹) ∘ ⇑f = id := funext fun z => f.symm_apply_apply z
    simp only [Set.mem_ofPred_eq] at hf ⊢
    conv_lhs => rw [← hf]
    rw [← Set.image_comp, h, Set.image_id]

/-- In a group the equation `g x = h` has exactly one solution. -/
theorem equation_solution (g h : G) : ∃! x, g * x = h :=
  ⟨g⁻¹ * h, mul_inv_cancel_left g h, fun _ hx => by
    rw [← hx, inv_mul_cancel_left]⟩

/-- The inverse of a product is the product of the inverses in the opposite
order. -/
theorem inverse_of_product (g h : G) : (g * h)⁻¹ = h⁻¹ * g⁻¹ :=
  mul_inv_rev g h

end Groups

/-! ### Mirrors of the plane -/

open Complex ComplexConjugate

/-- The mirror in the line through `0` that makes the angle `α` with the
real axis, `z ↦ e^{2iα} z̄`. -/
noncomputable def mirror (α : ℝ) : Equiv.Perm ℂ where
  toFun := Reflections.lineRefl α
  invFun := Reflections.lineRefl α
  left_inv z := by simp [Reflections.lineRefl_lineRefl]
  right_inv z := by simp [Reflections.lineRefl_lineRefl]

private lemma mirror_apply (α : ℝ) (z : ℂ) :
    mirror α z = exp (2 * α * I) * conj z := rfl

/-- `mirror α` deserves its name: it keeps every distance, and the points
that it keeps are exactly the points `t e^{iα}` of its line. -/
theorem mirror_is_mirror (α : ℝ) :
    (∀ z w, ‖mirror α z - mirror α w‖ = ‖z - w‖) ∧
      ∀ z, mirror α z = z ↔ ∃ t : ℝ, z = t * exp (α * I) := by
  have e2 : exp (2 * α * I) = exp (α * I) * exp (α * I) := by
    rw [← exp_add]; congr 1; ring
  have ec : conj (exp (α * I)) = exp (-(α * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have e1 : exp (α * I) * exp (-(α * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  refine ⟨fun z w => ?_, fun z => ⟨fun h => ?_, ?_⟩⟩
  · rw [mirror_apply, mirror_apply, ← mul_sub, ← map_sub, norm_mul, norm_conj]
    have e : (2 * α * I : ℂ) = ((2 * α : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_exp_ofReal_mul_I, one_mul]
  · rw [mirror_apply, e2] at h
    -- `w = z e^{-iα}` is real
    have hw : conj (z * exp (-(α * I))) = z * exp (-(α * I)) := by
      have ec' : conj (exp (-(α * I))) = exp (α * I) := by
        rw [← ec, conj_conj]
      rw [map_mul, ec']
      calc conj z * exp (α * I)
          = (exp (α * I) * exp (-(α * I))) * (conj z * exp (α * I)) := by
            rw [e1, one_mul]
        _ = (exp (α * I) * exp (α * I) * conj z) * exp (-(α * I)) := by ring
        _ = z * exp (-(α * I)) := by rw [h]
    obtain ⟨t, ht⟩ := conj_eq_iff_real.mp hw
    refine ⟨t, ?_⟩
    rw [← ht, mul_assoc, mul_comm (exp (-(α * I))), e1, mul_one]
  · rintro ⟨t, rfl⟩
    rw [mirror_apply, map_mul, conj_ofReal, ec, e2]
    linear_combination (t * exp (α * I)) * e1

/-- **Two mirrors make a rotation.** A mirror used twice does nothing, and
the mirror at the angle `α` followed by the mirror at the angle `β` is the
rotation by `2 (β - α)`. -/
theorem mirror_product (α β : ℝ) :
    mirror α * mirror α = 1 ∧
      ∀ z, (mirror β * mirror α) z = exp (2 * (β - α) * I) * z :=
  ⟨Equiv.ext fun z => (mirror α).left_inv z,
    fun z => Reflections.lineRefl_lineRefl α β z⟩

/-! ### The square -/

/-- The mirror `a` in the horizontal axis. -/
noncomputable def mirrorA : Equiv.Perm ℂ := mirror 0

/-- The mirror `b` in the diagonal `y = x`, at the angle `45°`. -/
noncomputable def mirrorB : Equiv.Perm ℂ := mirror (Real.pi / 4)

private lemma mirrorA_apply (z : ℂ) : mirrorA z = conj z := by
  simp [mirrorA, mirror_apply]

private lemma mirrorB_apply (z : ℂ) : mirrorB z = I * conj z := by
  have e : (2 * ((Real.pi / 4 : ℝ) : ℂ) * I) = Real.pi / 2 * I := by
    push_cast; ring
  rw [mirrorB, mirror_apply, e, exp_pi_div_two_mul_I]

/-- The seven words other than `1` in coordinates. -/
theorem square_words (x y : ℝ) :
    (mirrorA ⟨x, y⟩ = ⟨x, -y⟩ ∧ mirrorB ⟨x, y⟩ = ⟨y, x⟩) ∧
      ((mirrorA * mirrorB) ⟨x, y⟩ = ⟨y, -x⟩ ∧
        (mirrorB * mirrorA) ⟨x, y⟩ = ⟨-y, x⟩) ∧
      ((mirrorA * mirrorB * mirrorA) ⟨x, y⟩ = ⟨-y, -x⟩ ∧
        (mirrorB * mirrorA * mirrorB) ⟨x, y⟩ = ⟨-x, y⟩) ∧
      (mirrorA * mirrorB * mirrorA * mirrorB) ⟨x, y⟩ = ⟨-x, -y⟩ := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [Complex.ext_iff, mirrorA_apply, mirrorB_apply]

/-- The three relations of the two mirrors of the square. -/
theorem square_relations :
    mirrorA * mirrorA = 1 ∧ mirrorB * mirrorB = 1 ∧
      (mirrorA * mirrorB) ^ 4 = 1 := by
  refine ⟨(mirror_product 0 0).1, (mirror_product _ 0).1, ?_⟩
  ext z
  simp [pow_succ, mirrorA_apply, mirrorB_apply, ← mul_assoc]

/-- **Eight words.** If `a² = b² = (ab)⁴ = 1` in any group, then every
element of the subgroup generated by `a` and `b` is one of eight words. -/
theorem eight_words {G : Type*} [Group G] (a b : G) (ha : a * a = 1)
    (hb : b * b = 1) (hab : (a * b) ^ 4 = 1) (g : G) :
    g ∈ Subgroup.closure {a, b} ↔
      g ∈ ({1, a, b, a * b, b * a, a * b * a, b * a * b, a * b * a * b} :
        Set G) := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have haa : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hbb : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  -- the relation in the form `baba = abab`
  have h4 : b * (a * (b * a)) = a * (b * (a * b)) := by
    have e : (a * b) ^ 4 = (a * (b * (a * b))) * (a * (b * (a * b))) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hab] at e
    have e2 : (a * (b * (a * b)))⁻¹ = a * (b * (a * b)) :=
      inv_eq_of_mul_eq_one_left e.symm
    simpa [mul_inv_rev, ha', hb', mul_assoc] using e2
  have h5 : b * (a * (b * (a * b))) = a * (b * a) := by
    rw [← h4, hbb]
  have sa : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
  have sb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
  have step : ∀ x ∈ ({a, b} : Set G), ∀ y,
      y ∈ ({1, a, b, a * b, b * a, a * b * a, b * a * b, a * b * a * b} :
        Set G) →
      x * y ∈ ({1, a, b, a * b, b * a, a * b * a, b * a * b,
        a * b * a * b} : Set G) := by
    rintro x (rfl | rfl) y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [mul_assoc, ha, hb, haa, hbb, h4, h5]
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction_left with
    | one => simp
    | mul_left x hx y _ ih => exact step x hx y ih
    | inv_mul_cancel x hx y _ ih =>
      rcases hx with rfl | rfl
      · rw [ha']; exact step _ (by simp) y ih
      · rw [hb']; exact step _ (by simp) y ih
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact sa
    · exact sb
    · exact mul_mem sa sb
    · exact mul_mem sb sa
    · exact mul_mem (mul_mem sa sb) sa
    · exact mul_mem (mul_mem sb sa) sb
    · exact mul_mem (mul_mem (mul_mem sa sb) sa) sb

/-- **The square has eight motions made of its two mirrors.** -/
theorem square_has_eight :
    Nat.card (Subgroup.closure {mirrorA, mirrorB}) = 8 := by
  let w : Fin 8 → Equiv.Perm ℂ := ![1, mirrorA, mirrorB,
    mirrorA * mirrorB, mirrorB * mirrorA, mirrorA * mirrorB * mirrorA,
    mirrorB * mirrorA * mirrorB, mirrorA * mirrorB * mirrorA * mirrorB]
  -- the number `10 x + y` tells the eight images of the point `(2, 1)` apart
  let q : Fin 8 → ℤ := ![21, 19, 12, 8, -8, -12, -19, -21]
  have hq : ∀ i, 10 * (w i ⟨2, 1⟩).re + (w i ⟨2, 1⟩).im = q i := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := square_words 2 1
    have hw : ∀ i, w i ⟨2, 1⟩ = (![⟨2, 1⟩, ⟨2, -1⟩, ⟨1, 2⟩, ⟨1, -2⟩, ⟨-1, 2⟩,
        ⟨-1, -2⟩, ⟨-2, 1⟩, ⟨-2, -1⟩] : Fin 8 → ℂ) i := by
      intro i
      fin_cases i
      exacts [rfl, h1, h2, h3, h4, h5, h6, h7]
    intro i
    rw [hw]
    fin_cases i <;> norm_num [q]
  have hw : Function.Injective w := by
    intro i j h
    have h' : (q i : ℝ) = q j := by rw [← hq, ← hq, h]
    exact (by decide : Function.Injective q) (by exact_mod_cast h')
  obtain ⟨ha, hb, hab⟩ := square_relations
  have e : (Subgroup.closure {mirrorA, mirrorB} : Set (Equiv.Perm ℂ))
      = Set.range w := by
    ext g
    rw [SetLike.mem_coe, eight_words _ _ ha hb hab g]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩,
        ⟨6, rfl⟩, ⟨7, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [w]
  rw [← SetLike.coe_sort_coe, e, Nat.card_range_of_injective hw]
  simp

/-- A distance-preserving map of the plane onto itself is `z ↦ u z + c` or
`z ↦ u z̄ + c` with `|u| = 1`. -/
private lemma motion_form (f : ℂ ≃ᵢ ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧
    ((∀ z, f z = u * z + f 0) ∨ ∀ z, f z = u * conj z + f 0) := by
  have h : ∀ z, f z = f.toRealLinearIsometryEquiv z + f 0 := fun z => by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  obtain ⟨u, hu | hu⟩ := linear_isometry_complex f.toRealLinearIsometryEquiv
  · refine ⟨u, Circle.norm_coe u, Or.inl fun z => ?_⟩
    rw [h z, hu, rotation_apply]
  · refine ⟨u, Circle.norm_coe u, Or.inr fun z => ?_⟩
    rw [h z, hu, LinearIsometryEquiv.trans_apply, rotation_apply,
      conjLIE_apply]

/-- A motion that carries a finite set with the centre of mass `0` onto
itself keeps the point `0`. -/
private lemma centre_fixed (S : Finset ℂ) (hS : S.Nonempty)
    (h0 : ∑ z ∈ S, z = 0) (f : ℂ ≃ᵢ ℂ) (hf : f '' S = S) : f 0 = 0 := by
  classical
  have h1 : S.image f = S := by exact_mod_cast hf
  have h2 : ∑ z ∈ S, f z = 0 := by
    rw [← h0]
    conv_rhs => rw [← h1]
    rw [Finset.sum_image f.injective.injOn]
  have hc : (S.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  obtain ⟨u, -, h | h⟩ := motion_form f
  · rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, mul_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc
  · rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← map_sum, h0, map_zero, mul_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc

/-- The four corners `(±1, ±1)` of the square. -/
def corners : Set ℂ := {⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩}

private lemma mem_corners (z : ℂ) :
    z ∈ corners ↔ z.re ^ 2 = 1 ∧ z.im ^ 2 = 1 := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  · rintro ⟨h, h'⟩
    rcases sq_eq_one_iff.mp h with h | h <;>
      rcases sq_eq_one_iff.mp h' with h' | h' <;>
      norm_num [corners, Complex.ext_iff, h, h']

/-- The seven words as maps of the complex plane. -/
private lemma word_maps (z : ℂ) :
    ((mirrorA * mirrorB) z = -I * z ∧ (mirrorB * mirrorA) z = I * z) ∧
      ((mirrorA * mirrorB * mirrorA) z = -I * conj z ∧
        (mirrorB * mirrorA * mirrorB) z = -1 * conj z) ∧
      (mirrorA * mirrorB * mirrorA * mirrorB) z = -1 * z := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [Equiv.Perm.mul_apply, mirrorA_apply, mirrorB_apply, map_mul,
      map_neg, conj_I, conj_conj]
  · linear_combination conj z * I_sq
  · linear_combination z * I_sq

private lemma motion_is_word (f : ℂ ≃ᵢ ℂ) (hf : f '' corners = corners) :
    f.toEquiv ∈ Subgroup.closure {mirrorA, mirrorB} := by
  classical
  obtain ⟨ra, rb, rab⟩ := square_relations
  -- the centre stays in place
  have h0 : f 0 = 0 := by
    refine centre_fixed {⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩} (by simp) ?_ f
      (by simpa [corners] using hf)
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton] <;> norm_num [Complex.ext_iff]
  -- the corner `(1, 1)` goes to a corner
  have h1 : f ⟨1, 1⟩ ∈ corners := by
    rw [← hf]
    exact Set.mem_image_of_mem f (by simp [corners])
  have hz : ∀ (g : Equiv.Perm ℂ), (∀ z, f z = g z) → f.toEquiv = g :=
    fun g h => Equiv.ext h
  have hi : (⟨1, 1⟩ : ℂ) * ⟨1, -1⟩ = 2 := by norm_num [Complex.ext_iff]
  have hc : conj (⟨1, 1⟩ : ℂ) = ⟨1, -1⟩ := by simp [Complex.ext_iff]
  rw [eight_words _ _ ra rb rab]
  obtain ⟨u, -, h | h⟩ := motion_form f
  · -- `f z = u z`, and `u` is `1`, `i`, `-1` or `-i`
    simp only [h0, add_zero] at h
    rw [h] at h1
    have key : ∀ c v : ℂ, c * ⟨1, -1⟩ = 2 * v → u * ⟨1, 1⟩ = c → u = v := by
      intro c v hv hu
      have : 2 * u = 2 * v := by rw [← hv, ← hu, mul_assoc, hi, mul_comm]
      exact mul_left_cancel₀ two_ne_zero this
    rcases h1 with hu | hu | hu | hu
    · have e : f.toEquiv = 1 := hz _ fun z => by
        rw [h, key _ 1 (by norm_num [Complex.ext_iff]) hu]; simp
      simp [e]
    · have e : f.toEquiv = mirrorB * mirrorA := hz _ fun z => by
        rw [h, key _ I (by norm_num [Complex.ext_iff]) hu,
          (word_maps z).1.2]
      simp [e]
    · have e : f.toEquiv = mirrorA * mirrorB * mirrorA * mirrorB :=
        hz _ fun z => by
          rw [h, key _ (-1) (by norm_num [Complex.ext_iff]) hu,
            (word_maps z).2.2]
      simp [e]
    · have e : f.toEquiv = mirrorA * mirrorB := hz _ fun z => by
        rw [h, key _ (-I) (by norm_num [Complex.ext_iff]) hu,
          (word_maps z).1.1]
      simp [e]
  · -- `f z = u z̄`, and `u` is again `1`, `i`, `-1` or `-i`
    simp only [h0, add_zero] at h
    rw [h, hc] at h1
    have key : ∀ c v : ℂ, c * ⟨1, 1⟩ = 2 * v → u * ⟨1, -1⟩ = c → u = v := by
      intro c v hv hu
      have : 2 * u = 2 * v := by
        rw [← hv, ← hu, mul_assoc, mul_comm (⟨1, -1⟩ : ℂ), hi, mul_comm]
      exact mul_left_cancel₀ two_ne_zero this
    rcases h1 with hu | hu | hu | hu
    · have e : f.toEquiv = mirrorB := hz _ fun z => by
        rw [h, key _ I (by norm_num [Complex.ext_iff]) hu, mirrorB_apply]
      simp [e]
    · have e : f.toEquiv = mirrorB * mirrorA * mirrorB := hz _ fun z => by
        rw [h, key _ (-1) (by norm_num [Complex.ext_iff]) hu,
          (word_maps z).2.1.2]
      simp [e]
    · have e : f.toEquiv = mirrorA * mirrorB * mirrorA := hz _ fun z => by
        rw [h, key _ (-I) (by norm_num [Complex.ext_iff]) hu,
          (word_maps z).2.1.1]
      simp [e]
    · have e : f.toEquiv = mirrorA := hz _ fun z => by
        rw [h, key _ 1 (by norm_num [Complex.ext_iff]) hu, one_mul,
          mirrorA_apply]
      simp [e]

private lemma words_keep_corners (g : Equiv.Perm ℂ)
    (hg : g ∈ Subgroup.closure {mirrorA, mirrorB}) :
    g '' corners = corners := by
  have ha : mirrorA '' corners = corners := by
    refine Set.Subset.antisymm ?_ fun z hz => ⟨mirrorA z, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simpa [mem_corners, mirrorA_apply] using hz
    · simpa [mem_corners, mirrorA_apply] using hz
    · simp [mirrorA_apply]
  have hb : mirrorB '' corners = corners := by
    refine Set.Subset.antisymm ?_ fun z hz => ⟨mirrorB z, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      simpa [mem_corners, mirrorB_apply, and_comm] using hz
    · simpa [mem_corners, mirrorB_apply, and_comm] using hz
    · simp [mirrorB_apply, ← mul_assoc]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    exacts [ha, hb]
  | one => simp
  | mul x y _ _ hx hy => rw [Equiv.Perm.coe_mul, Set.image_comp, hy, hx]
  | inv x _ hx =>
    rw [← hx, ← Set.image_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel, hx]
    simp

/-- **These are all motions of the square.** A distance-preserving map `f` of
the plane carries the corners of the square onto the corners exactly when it
is one of the eight products of the mirrors `a` and `b`. -/
theorem square_motions (f : ℂ ≃ᵢ ℂ) :
    f '' corners = corners ↔
      f.toEquiv ∈ Subgroup.closure {mirrorA, mirrorB} :=
  ⟨motion_is_word f, words_keep_corners f.toEquiv⟩

/-! ### Two mirrors at the angle `π / n` -/

/-- If `a² = b² = 1` and `r = b a`, then every product of `a` and `b` is a
power of `r` or a power of `r` followed on the right by `a`. -/
private lemma words_normal_form {G : Type*} [Group G] (a b : G)
    (ha : a * a = 1) (hb : b * b = 1) :
    a * (b * a) * a = (b * a)⁻¹ ∧ ∀ g ∈ Subgroup.closure {a, b},
      ∃ k : ℤ, g = (b * a) ^ k ∨ g = (b * a) ^ k * a := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have h1 : a * (b * a) * a = (b * a)⁻¹ := by
    rw [mul_inv_rev, ha', hb', mul_assoc, mul_assoc, ha, mul_one]
  have h2 : ∀ k : ℤ, a * (b * a) ^ k = (b * a) ^ (-k) * a := by
    intro k
    have e : a * (b * a) ^ k * a⁻¹ = (a * (b * a) * a⁻¹) ^ k :=
      (conj_zpow).symm
    rw [ha', h1, inv_zpow'] at e
    rw [← e, mul_assoc, ha, mul_one]
  have h3 : ∀ k : ℤ, b * (b * a) ^ k = (b * a) ^ (1 - k) * a := by
    intro k
    have e : b = (b * a) * a := by rw [mul_assoc, ha, mul_one]
    calc b * (b * a) ^ k = (b * a) * (a * (b * a) ^ k) := by
          rw [← mul_assoc, ← e]
      _ = (b * a) ^ (1 - k) * a := by
          rw [h2, ← mul_assoc, ← zpow_one_add]
          rfl
  have step : ∀ x ∈ ({a, b} : Set G), ∀ y,
      (∃ k : ℤ, y = (b * a) ^ k ∨ y = (b * a) ^ k * a) →
      ∃ k : ℤ, x * y = (b * a) ^ k ∨ x * y = (b * a) ^ k * a := by
    rintro x (rfl | rfl) y ⟨k, rfl | rfl⟩
    · exact ⟨-k, Or.inr (h2 k)⟩
    · exact ⟨-k, Or.inl (by rw [← mul_assoc, h2, mul_assoc, ha, mul_one])⟩
    · exact ⟨1 - k, Or.inr (h3 k)⟩
    · exact ⟨1 - k, Or.inl (by rw [← mul_assoc, h3, mul_assoc, ha, mul_one])⟩
  refine ⟨h1, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_left x hx y _ ih => exact step x hx y ih
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with rfl | rfl
    · rw [ha']; exact step _ (by simp) y ih
    · rw [hb']; exact step _ (by simp) y ih

section Dihedral

variable (n : ℕ) [NeZero n]

private lemma conj_char (j : ZMod n) :
    conj (ZMod.stdAddChar j : ℂ) = ZMod.stdAddChar (-j) :=
  (AddChar.map_neg_eq_conj _ _).symm

/-- The dihedral group acts on the plane by rotations and mirrors. -/
private noncomputable def dihedralEnd :
    DihedralGroup n →* Function.End ℂ where
  toFun
    | .r i => fun z => ZMod.stdAddChar i * z
    | .sr i => fun z => ZMod.stdAddChar (-i) * conj z
  map_one' := by
    funext z
    change ZMod.stdAddChar (0 : ZMod n) * z = z
    rw [AddChar.map_zero_eq_one, one_mul]
  map_mul' := by
    rintro (i | i) (j | j) <;> funext z
    · change ZMod.stdAddChar (i + j) * z =
        ZMod.stdAddChar i * (ZMod.stdAddChar j * z)
      rw [AddChar.map_add_eq_mul, mul_assoc]
    · change ZMod.stdAddChar (-(j - i)) * conj z =
        ZMod.stdAddChar i * (ZMod.stdAddChar (-j) * conj z)
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    · change ZMod.stdAddChar (-(i + j)) * conj z =
        ZMod.stdAddChar (-i) * conj (ZMod.stdAddChar j * z)
      rw [map_mul, conj_char, ← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    · change ZMod.stdAddChar (j - i) * z =
        ZMod.stdAddChar (-i) * conj (ZMod.stdAddChar (-j) * conj z)
      rw [map_mul, conj_char, conj_conj, ← mul_assoc,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring

private lemma dihedralEnd_injective :
    Function.Injective (dihedralEnd n) := by
  have hne : ∀ i : ZMod n, (ZMod.stdAddChar i : ℂ) ≠ 0 := by
    intro i h
    have e := AddChar.map_add_eq_mul (ZMod.stdAddChar (N := n)) i (-i)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at e
    exact one_ne_zero e
  have key : ∀ i j : ZMod n,
      dihedralEnd n (.r i) ≠ dihedralEnd n (.sr j) := by
    intro i j h
    have h1 := congrFun h 1
    have h2 := congrFun h I
    change ZMod.stdAddChar i * 1 = ZMod.stdAddChar (-j) * conj 1 at h1
    change ZMod.stdAddChar i * I = ZMod.stdAddChar (-j) * conj I at h2
    rw [map_one, mul_one, mul_one] at h1
    rw [← h1, conj_I] at h2
    have h3 : (ZMod.stdAddChar i : ℂ) * (2 * I) = 0 := by
      linear_combination h2
    simp [hne i] at h3
  rintro (i | i) (j | j) h
  · have h1 := congrFun h 1
    change ZMod.stdAddChar i * 1 = ZMod.stdAddChar j * 1 at h1
    rw [mul_one, mul_one] at h1
    rw [ZMod.injective_stdAddChar h1]
  · exact absurd h (key i j)
  · exact absurd h.symm (key j i)
  · have h1 := congrFun h 1
    change ZMod.stdAddChar (-i) * conj 1 = ZMod.stdAddChar (-j) * conj 1 at h1
    rw [map_one, mul_one, mul_one] at h1
    rw [neg_injective (ZMod.injective_stdAddChar h1)]

private lemma dihedral_generated :
    Subgroup.closure {(.sr 0 : DihedralGroup n), .sr (-1)} = ⊤ := by
  rw [eq_top_iff]
  have h0 : (.sr 0 : DihedralGroup n) ∈
      Subgroup.closure {(.sr 0 : DihedralGroup n), .sr (-1)} :=
    Subgroup.subset_closure (by simp)
  have h1 : (.r 1 : DihedralGroup n) ∈
      Subgroup.closure {(.sr 0 : DihedralGroup n), .sr (-1)} := by
    have e : (.r 1 : DihedralGroup n) = .sr (-1) * .sr 0 := by
      rw [DihedralGroup.sr_mul_sr]; congr 1; ring
    rw [e]
    exact mul_mem (Subgroup.subset_closure (by simp)) h0
  have hr : ∀ i : ZMod n, (.r i : DihedralGroup n) ∈
      Subgroup.closure {(.sr 0 : DihedralGroup n), .sr (-1)} := by
    intro i
    have e : (.r i : DihedralGroup n) = .r 1 ^ i.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [e]
    exact pow_mem h1 _
  rintro (i | i) -
  · exact hr i
  · have e : (.sr i : DihedralGroup n) = .sr 0 * .r i := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [e]
    exact mul_mem h0 (hr i)

end Dihedral

/-- **The dihedral group.** The group of the two mirrors at the angle `π / n`
is a copy of the dihedral group of Mathlib, whose elements are written `r i`
and `sr i` with `i` modulo `n`. -/
theorem dihedral_group (n : ℕ) [NeZero n] :
    Nonempty (DihedralGroup n ≃*
      Subgroup.closure {mirror 0, mirror (Real.pi / n)}) := by
  set φ : DihedralGroup n →* Equiv.Perm ℂ := (dihedralEnd n).toHomPerm with hφ
  have hinj : Function.Injective φ := by
    intro g h e
    apply dihedralEnd_injective n
    funext z
    exact congrArg (fun f : Equiv.Perm ℂ => f z) e
  have h0 : φ (.sr 0) = mirror 0 := by
    ext z
    change ZMod.stdAddChar (-(0 : ZMod n)) * conj z = mirror 0 z
    simp [mirror_apply]
  have h1 : φ (.sr (-1)) = mirror (Real.pi / n) := by
    ext z
    change ZMod.stdAddChar (-(-1 : ZMod n)) * conj z = mirror (Real.pi / n) z
    have e : (-(-1 : ZMod n)) = ((1 : ℤ) : ZMod n) := by simp
    rw [e, ZMod.stdAddChar_coe, mirror_apply]
    congr 2
    push_cast
    ring
  have e : Subgroup.closure {mirror 0, mirror (Real.pi / n)} = φ.range := by
    rw [MonoidHom.range_eq_map, ← dihedral_generated n, MonoidHom.map_closure,
      Set.image_pair, h0, h1]
  rw [e]
  exact ⟨MonoidHom.ofInjective hinj⟩

private lemma dihedral_card (n : ℕ) [NeZero n] :
    Nat.card (Subgroup.closure {mirror 0, mirror (Real.pi / n)}) = 2 * n := by
  obtain ⟨e⟩ := dihedral_group n
  rw [← DihedralGroup.nat_card (n := n)]
  exact (Nat.card_congr e.toEquiv).symm

private lemma rotation_power (n k : ℕ) (z : ℂ) :
    ((mirror (Real.pi / n) * mirror 0) ^ k) z =
      exp (2 * Real.pi * I / n) ^ k * z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, (mirror_product 0 _).2,
      ← mul_assoc, pow_succ']
    congr 3
    push_cast
    ring

/-- **Two mirrors at the angle `π / n`.** Let `r = b a` be the product of the
two mirrors. Then `rⁿ = 1` and `a r a = r⁻¹`, the products of the mirrors are
the motions `rᵏ` and `rᵏ a` with `0 ≤ k < n`, the motion `rᵏ a` is the mirror
at the angle `k π / n`, and there are exactly `2 n` motions. -/
theorem two_mirrors_dihedral (n : ℕ) [NeZero n] (a b r : Equiv.Perm ℂ)
    (ha : a = mirror 0) (hb : b = mirror (Real.pi / n)) (hr : r = b * a) :
    (a * a = 1 ∧ b * b = 1 ∧ r ^ n = 1 ∧ a * r * a = r⁻¹) ∧
      (∀ g, g ∈ Subgroup.closure {a, b} ↔
        ∃ k < n, g = r ^ k ∨ g = r ^ k * a) ∧
      (∀ k : ℕ, r ^ k * a = mirror (k * (Real.pi / n))) ∧
      Nat.card (Subgroup.closure {a, b}) = 2 * n := by
  have haa : a * a = 1 := by rw [ha]; exact (mirror_product 0 0).1
  have hbb : b * b = 1 := by rw [hb]; exact (mirror_product _ 0).1
  have hrn : r ^ n = 1 := by
    have hp : ∀ (m : ℕ) (z : ℂ),
        (r ^ m) z = exp (m * (2 * Real.pi / n * I)) * z := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hr, hb, ha,
          (mirror_product 0 _).2, ← mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring
    ext z
    rw [hp, Equiv.Perm.one_apply]
    have hn : (n : ℂ) ≠ 0 := NeZero.ne _
    have e : (n : ℂ) * (2 * Real.pi / n * I) = 2 * Real.pi * I := by
      field_simp
    rw [e, exp_two_pi_mul_I, one_mul]
  obtain ⟨h1, h2⟩ := words_normal_form a b haa hbb
  rw [← hr] at h1 h2
  refine ⟨⟨haa, hbb, hrn, h1⟩, fun g => ⟨fun hg => ?_, ?_⟩, fun k => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := h2 g hg
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have e : r ^ k = r ^ (k % n).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'),
        Int.emod_def, zpow_sub, zpow_mul, zpow_natCast, hrn, one_zpow,
        inv_one, mul_one]
    refine ⟨(k % n).toNat, ?_, by rwa [e] at hk⟩
    have := Int.emod_lt_of_pos k hn
    omega
  · have sa : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    have sb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    have sr : r ∈ Subgroup.closure {a, b} := by rw [hr]; exact mul_mem sb sa
    rintro ⟨k, -, rfl | rfl⟩
    · exact pow_mem sr k
    · exact mul_mem (pow_mem sr k) sa
  · ext z
    rw [hr, hb, ha, Equiv.Perm.mul_apply, rotation_power, mirror_apply,
      mirror_apply, ← mul_assoc, ← exp_natCast_mul, ← exp_add]
    congr 2
    push_cast
    ring
  · rw [ha, hb]
    exact dihedral_card n

private lemma roots_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z = 0 := by
  have hp := isPrimitiveRoot_exp n (by omega)
  set w := exp (2 * Real.pi * I / n)
  have hw : w ≠ 1 := hp.ne_one (by omega)
  have hw0 : w ≠ 0 := exp_ne_zero _
  have h : w * ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z =
      ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.mulLeft₀ w hw0) (fun z => ?_)
      fun z _ => rfl
    rw [Polynomial.mem_nthRootsFinset (by omega),
      Polynomial.mem_nthRootsFinset (by omega)]
    change z ^ n = 1 ↔ (w * z) ^ n = 1
    rw [mul_pow, hp.pow_eq_one, one_mul]
  have h' : (w - 1) * ∑ z ∈ Polynomial.nthRootsFinset n (1 : ℂ), z = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hw)

/-- **The motions of a regular polygon.** Let the corners be the points
`z` with `zⁿ = 1`. A distance-preserving map of the plane carries the corners
onto the corners exactly when it is one of the `2 n` products of the two
mirrors at the angle `π / n`. -/
theorem polygon_motions (n : ℕ) (hn : 2 ≤ n) (f : ℂ ≃ᵢ ℂ) :
    f '' {z | z ^ n = 1} = {z | z ^ n = 1} ↔
      f.toEquiv ∈ Subgroup.closure {mirror 0, mirror (Real.pi / n)} := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨-, hw, -⟩ := two_mirrors_dihedral n _ _ _ rfl rfl rfl
  have hr := rotation_power n
  have hp := isPrimitiveRoot_exp n (by omega)
  have h0 : ∀ z, mirror 0 z = conj z := fun z => by simp [mirror_apply]
  rw [hw]
  constructor
  · intro hf
    have hS : ((Polynomial.nthRootsFinset n (1 : ℂ) : Finset ℂ) : Set ℂ) =
        {z | z ^ n = 1} := by
      ext z
      simp [Polynomial.mem_nthRootsFinset (show 0 < n by omega)]
    have hc : f 0 = 0 := centre_fixed (Polynomial.nthRootsFinset n (1 : ℂ))
      ⟨1, (Polynomial.mem_nthRootsFinset (by omega) 1).mpr (one_pow n)⟩
      (roots_sum n hn) f (by rw [hS, hf])
    have h1 : f 1 ∈ {z : ℂ | z ^ n = 1} := by
      rw [← hf]
      exact Set.mem_image_of_mem f (one_pow n)
    obtain ⟨k, hk, e⟩ := hp.eq_pow_of_pow_eq_one h1
    obtain ⟨u, -, h | h⟩ := motion_form f <;> simp only [hc, add_zero] at h
    · have hu : u = f 1 := by rw [h, mul_one]
      refine ⟨k, hk, Or.inl (Equiv.ext fun z => ?_)⟩
      rw [hr, e, ← hu]
      exact h z
    · have hu : u = f 1 := by rw [h, map_one, mul_one]
      refine ⟨k, hk, Or.inr (Equiv.ext fun z => ?_)⟩
      rw [Equiv.Perm.mul_apply, hr, e, ← hu, h0]
      exact h z
  · have hwn : ∀ k : ℕ, (exp (2 * Real.pi * I / n) ^ k) ^ n = 1 := by
      intro k
      rw [← pow_mul, mul_comm k n, pow_mul, hp.pow_eq_one, one_pow]
    have key : ∀ g : ℂ ≃ᵢ ℂ, (∀ z, (g z) ^ n = 1 ↔ z ^ n = 1) →
        g '' {z | z ^ n = 1} = {z | z ^ n = 1} := by
      intro g hg
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hg y).mpr hy
      · intro hz
        refine ⟨g.symm z, ?_, g.apply_symm_apply z⟩
        have := hg (g.symm z)
        rw [g.apply_symm_apply] at this
        exact this.mp hz
    have hconj : ∀ z : ℂ, (conj z) ^ n = 1 ↔ z ^ n = 1 := by
      intro z
      rw [← map_pow]
      constructor
      · intro h
        have := congrArg conj h
        rwa [conj_conj, map_one] at this
      · intro h
        rw [h, map_one]
    rintro ⟨k, -, e | e⟩ <;> refine key f fun z => ?_
    · have : f z = exp (2 * Real.pi * I / n) ^ k * z := by
        rw [← hr, ← e]; rfl
      rw [this, mul_pow, hwn, one_mul]
    · have : f z = exp (2 * Real.pi * I / n) ^ k * conj z := by
        rw [← h0, ← hr, ← Equiv.Perm.mul_apply, ← e]; rfl
      rw [this, mul_pow, hwn, one_mul, hconj]

/-- **The angle matters.** Two mirrors at the angle of one radian generate
an infinite group: no power of their product is the identity, because `π` is
irrational. -/
theorem one_radian_never_returns :
    (∀ k : ℕ, 0 < k → (mirror 1 * mirror 0) ^ k ≠ 1) ∧
      Infinite (Subgroup.closure {mirror 0, mirror 1}) := by
  have key : ∀ k : ℕ, 0 < k → (mirror 1 * mirror 0) ^ k ≠ 1 := by
    intro k hk
    have hp : ∀ (m : ℕ) (z : ℂ),
        ((mirror 1 * mirror 0) ^ m) z = exp (2 * m * I) * z := by
      intro m
      induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, ih, (mirror_product 0 1).2,
          ← mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring
    intro h
    have h1 := hp k 1
    rw [h, Equiv.Perm.one_apply, mul_one] at h1
    obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h1.symm
    have h2 : (k : ℂ) = m * Real.pi := by
      have : (2 * I : ℂ) ≠ 0 := by simp
      apply mul_right_cancel₀ this
      linear_combination hm
    have h3 : (k : ℝ) = m * Real.pi := by exact_mod_cast h2
    have hm0 : (m : ℝ) ≠ 0 := by
      rintro hm0
      rw [hm0, zero_mul] at h3
      exact hk.ne' (by exact_mod_cast h3)
    apply irrational_pi
    refine ⟨(k : ℚ) / m, ?_⟩
    push_cast
    rw [h3]
    field_simp
  refine ⟨key, ?_⟩
  have hi : ¬ IsOfFinOrder (mirror 1 * mirror 0) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, h⟩
    exact key k hk h
  have hle : Subgroup.zpowers (mirror 1 * mirror 0) ≤
      Subgroup.closure {mirror 0, mirror 1} := by
    rw [Subgroup.zpowers_le]
    exact mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
  have := infinite_zpowers.mpr hi
  exact Infinite.of_injective _ (Subgroup.inclusion_injective hle)

/-! ### Every finite group of motions -/

/-- A finite group of motions keeps a point, the centre of mass of an orbit.
Every motion of the group is a rotation about it or a mirror through it. -/
private lemma centred_form (G : Subgroup (ℂ ≃ᵢ ℂ)) [Finite G] :
    ∃ p : ℂ, ∀ g ∈ G, ∃ u : ℂ, ‖u‖ = 1 ∧
      ((∀ z, g z = p + u * (z - p)) ∨ ∀ z, g z = p + u * conj (z - p)) := by
  classical
  have := Fintype.ofFinite G
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨(∑ f : G, (f : ℂ ≃ᵢ ℂ) 0) / Fintype.card G, fun g hg => ?_⟩
  set S : ℂ := ∑ f : G, (f : ℂ ≃ᵢ ℂ) 0 with hS
  have hs : ∑ f : G, g ((f : ℂ ≃ᵢ ℂ) 0) = S :=
    Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : G)) _ _ fun f => rfl
  obtain ⟨u, hu, h | h⟩ := motion_form g
  · refine ⟨u, hu, Or.inl fun z => ?_⟩
    rw [Finset.sum_congr rfl fun f _ => h _, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← hS, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    rw [h z]
    field_simp
    linear_combination hs
  · refine ⟨u, hu, Or.inr fun z => ?_⟩
    rw [Finset.sum_congr rfl fun f _ => h _, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← map_sum, ← hS, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hs
    rw [h z, map_sub, map_div₀, map_natCast]
    field_simp
    linear_combination hs

/-- The rotations about `p` in a finite group of motions: their factors are
the solutions of `uⁿ = 1`, where `n` is the number of these rotations. -/
private lemma rotation_factors (G : Subgroup (ℂ ≃ᵢ ℂ)) [Finite G] (p : ℂ) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : ℂ,
      (∃ g ∈ G, ∀ z, g z = p + u * (z - p)) ↔ u ^ n = 1 := by
  let R : Subgroup ℂˣ :=
    { carrier := {u | ∃ g ∈ G, ∀ z, g z = p + u * (z - p)}
      one_mem' := ⟨1, G.one_mem, fun z => by simp⟩
      mul_mem' := by
        rintro u v ⟨g, hg, h⟩ ⟨g', hg', h'⟩
        refine ⟨g * g', G.mul_mem hg hg', fun z => ?_⟩
        rw [IsometryEquiv.mul_apply, h', h, Units.val_mul]
        ring
      inv_mem' := by
        rintro u ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, fun z => ?_⟩
        apply g.injective
        rw [IsometryEquiv.apply_inv_self, h, add_sub_cancel_left,
          ← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel] }
  have hR : ∀ u : ℂˣ, u ∈ R ↔ ∃ g ∈ G, ∀ z, g z = p + u * (z - p) :=
    fun u => Iff.rfl
  have hf : Finite R := by
    choose φ hφ h using fun u : R => (hR u).mp u.2
    refine Finite.of_injective (fun u : R => (⟨φ u, hφ u⟩ : G)) ?_
    intro u v e
    have e' : φ u = φ v := congrArg Subtype.val e
    have h1 := h u (p + 1)
    rw [e', h v] at h1
    apply Subtype.ext
    apply Units.ext
    linear_combination -h1
  have hn : 0 < Nat.card R := Nat.card_pos
  have : NeZero (Nat.card R) := ⟨hn.ne'⟩
  have e : R = rootsOfUnity (Nat.card R) ℂ := by
    refine Subgroup.eq_of_le_of_card_ge (fun u hu => ?_)
      (Complex.card_rootsOfUnity _).le
    rw [_root_.mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : R)))
  refine ⟨Nat.card R, hn, fun u => ⟨?_, fun hu => ?_⟩⟩
  · rintro ⟨g, hg, h⟩
    have hu : u ≠ 0 := by
      rintro rfl
      have : g 0 = g 1 := by rw [h, h]; ring
      exact zero_ne_one (g.injective this)
    have hm : Units.mk0 u hu ∈ R := (hR _).mpr ⟨g, hg, h⟩
    rw [e, _root_.mem_rootsOfUnity] at hm
    simpa using congrArg Units.val hm
  · have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hu
      exact zero_ne_one hu
    have hm : Units.mk0 u hu0 ∈ R := by
      rw [e, _root_.mem_rootsOfUnity]
      ext
      simpa using hu
    exact (hR _).mp hm

/-- **Leonardo's theorem.** A finite group of motions of the plane is, up to
its position, one of two: for some `n ≥ 1` there is a motion `m` that carries
it to the group of the `n` rotations `rᵏ`, or to the group of the two mirrors
at the angle `π / n`. -/
theorem finite_groups_of_motions (G : Subgroup (ℂ ≃ᵢ ℂ)) [Finite G] :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ℂ ≃ᵢ ℂ,
      (∀ f, f ∈ G ↔ ∃ k < n, (m * f * m⁻¹).toEquiv =
        (mirror (Real.pi / n) * mirror 0) ^ k) ∨
      ∀ f, f ∈ G ↔ (m * f * m⁻¹).toEquiv ∈
        Subgroup.closure {mirror 0, mirror (Real.pi / n)} := by
  obtain ⟨p, form⟩ := centred_form G
  obtain ⟨n, hn, hR⟩ := rotation_factors G p
  have : NeZero n := ⟨hn.ne'⟩
  have hp := isPrimitiveRoot_exp n hn.ne'
  set ω := exp (2 * Real.pi * I / n) with hω
  have hk : ∀ k : ℕ, (ω ^ k) ^ n = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  -- the motion `z ↦ w (z - p)`
  let M : Circle → ℂ ≃ᵢ ℂ := fun w =>
    (rotation w).toIsometryEquiv * IsometryEquiv.subRight p
  have hM : ∀ w z, M w z = w * (z - p) := fun w z => rfl
  have hMi : ∀ w z, (M w)⁻¹ z = p + (w : ℂ)⁻¹ * z := by
    intro w z
    apply (M w).injective
    rw [IsometryEquiv.apply_inv_self, hM, add_sub_cancel_left, ← mul_assoc,
      mul_inv_cancel₀ (Circle.coe_ne_zero w), one_mul]
  have hconj : ∀ w f (q : Equiv.Perm ℂ), (M w * f * (M w)⁻¹).toEquiv = q ↔
      ∀ z, f z = p + (w : ℂ)⁻¹ * q (w * (z - p)) := by
    intro w f q
    constructor
    · intro e z
      have h1 : (M w * f * (M w)⁻¹) (M w z) = q (M w z) :=
        congrArg (fun g : Equiv.Perm ℂ => g (M w z)) e
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        IsometryEquiv.inv_apply_self, hM, hM] at h1
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero w),
        one_mul, add_sub_cancel]
    · intro h
      ext z
      change M w (f ((M w)⁻¹ z)) = q z
      rw [hM, h, hMi, add_sub_cancel_left, add_sub_cancel_left, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero w), one_mul,
        one_mul]
  by_cases hs : ∃ s ∈ G, ∃ v : ℂ, ‖v‖ = 1 ∧
      ∀ z, s z = p + v * conj (z - p)
  · -- there is a mirror: turn its line to the horizontal axis
    obtain ⟨s, hsG, v, hv, hsz⟩ := hs
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) ^ 2 * v = 1 := by
      refine ⟨Circle.exp (-(arg v / 2)), ?_⟩
      have h1 : v = exp (arg v * I) := by
        have := norm_mul_exp_arg_mul_I v
        rw [hv, ofReal_one, one_mul] at this
        exact this.symm
      conv_lhs => rw [h1]
      rw [Circle.coe_exp, ← exp_natCast_mul, ← exp_add, ← exp_zero]
      congr 1
      rw [← h1]
      push_cast
      ring
    have hwc : conj (w : ℂ) = (w : ℂ)⁻¹ := (Circle.coe_inv_eq_conj w).symm
    have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
    have hwv : (w : ℂ)⁻¹ * (w : ℂ)⁻¹ = v := by
      field_simp
      linear_combination -hw
    refine ⟨n, hn, M w, Or.inr fun f => ?_⟩
    obtain ⟨-, hcl, -⟩ := two_mirrors_dihedral n _ _ _ rfl rfl rfl
    rw [hcl]
    constructor
    · intro hf
      obtain ⟨u, hu, h | h⟩ := form f hf
      · obtain ⟨k, hkn, e⟩ :=
          hp.eq_pow_of_pow_eq_one ((hR u).mp ⟨f, hf, h⟩)
        refine ⟨k, hkn, Or.inl ((hconj w f _).mpr fun z => ?_)⟩
        rw [rotation_power, ← hω, e, h z]
        field_simp
      · have h2 : ∀ z, (f * s) z = p + (u * conj v) * (z - p) := by
          intro z
          rw [IsometryEquiv.mul_apply, h, hsz, add_sub_cancel_left, map_mul,
            conj_conj]
          ring
        obtain ⟨k, hkn, e⟩ := hp.eq_pow_of_pow_eq_one
          ((hR _).mp ⟨f * s, G.mul_mem hf hsG, h2⟩)
        have hvv : v * conj v = 1 := by
          rw [mul_conj, normSq_eq_norm_sq, hv]; simp
        have hu' : u = ω ^ k * v := by
          rw [e]
          linear_combination (-u) * hvv
        refine ⟨k, hkn, Or.inr ((hconj w f _).mpr fun z => ?_)⟩
        rw [Equiv.Perm.mul_apply, rotation_power, ← hω, mirror_apply, h z,
          hu', map_mul, hwc]
        simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul]
        linear_combination (-(ω ^ k * conj (z - p))) * hwv
    · rintro ⟨k, -, e | e⟩
      · obtain ⟨g, hg, h⟩ := (hR (ω ^ k)).mpr (hk k)
        have : f = g := by
          ext z
          rw [(hconj w f _).mp e z, rotation_power, ← hω, h z]
          field_simp
        rwa [this]
      · obtain ⟨g, hg, h⟩ := (hR (ω ^ k)).mpr (hk k)
        have : f = g * s := by
          ext z
          rw [(hconj w f _).mp e z, Equiv.Perm.mul_apply, rotation_power,
            ← hω, mirror_apply, map_mul, hwc, IsometryEquiv.mul_apply, hsz,
            h, add_sub_cancel_left]
          simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul]
          linear_combination (ω ^ k * conj (z - p)) * hwv
        rw [this]
        exact G.mul_mem hg hsG
  · -- only rotations
    refine ⟨n, hn, M 1, Or.inl fun f => ?_⟩
    constructor
    · intro hf
      obtain ⟨u, hu, h | h⟩ := form f hf
      · obtain ⟨k, hkn, e⟩ :=
          hp.eq_pow_of_pow_eq_one ((hR u).mp ⟨f, hf, h⟩)
        refine ⟨k, hkn, (hconj 1 f _).mpr fun z => ?_⟩
        rw [rotation_power, ← hω, e, h z]
        simp
      · exact absurd ⟨f, hf, u, hu, h⟩ hs
    · rintro ⟨k, -, e⟩
      obtain ⟨g, hg, h⟩ := (hR (ω ^ k)).mpr (hk k)
      have : f = g := by
        ext z
        rw [(hconj 1 f _).mp e z, rotation_power, ← hω, h z]
        simp
      rwa [this]

/-! ## Cosets and Lagrange's theorem -/

section Lagrange

variable {G : Type*} [Group G]

/-- **Cosets.** For a subgroup `H` the relation `g⁻¹ h ∈ H` is an equivalence
relation, the class of `g` is the coset `g H = {g k : k ∈ H}`, and every coset
has as many elements as `H`. -/
theorem coset_facts (H : Subgroup G) :
    (Equivalence fun g h : G => g⁻¹ * h ∈ H) ∧
      ∀ g : G, {h | g⁻¹ * h ∈ H} = {x | ∃ k ∈ H, g * k = x} ∧
        Nat.card {x | ∃ k ∈ H, g * k = x} = Nat.card H := by
  refine ⟨⟨fun g => by simp, fun {g h} hg => ?_, fun {g h k} hg hh => ?_⟩,
    fun g => ⟨?_, ?_⟩⟩
  · simpa using H.inv_mem hg
  · simpa [mul_assoc] using H.mul_mem hg hh
  · ext x
    constructor
    · exact fun hx => ⟨g⁻¹ * x, hx, mul_inv_cancel_left g x⟩
    · rintro ⟨k, hk, rfl⟩
      simpa using hk
  · refine Nat.card_congr ⟨fun x => ⟨g⁻¹ * x, ?_⟩,
      fun k => ⟨g * k, k, k.2, rfl⟩, fun x => by simp, fun k => by simp⟩
    obtain ⟨x, k, hk, rfl⟩ := x
    simpa using hk

/-- **Lagrange's theorem.** The number of elements of a finite group is the
number of cosets of a subgroup times the number of elements of the subgroup;
so the second number divides the first. -/
theorem lagrange [Finite G] (H : Subgroup G) :
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H ∧ Nat.card H ∣ Nat.card G :=
  ⟨Subgroup.card_eq_card_quotient_mul_card_subgroup H,
    Subgroup.card_subgroup_dvd_card H⟩

/-- In a finite group the order of an element divides the order of the group,
and the power of the element to the order of the group is the identity. -/
theorem order_divides [Finite G] (g : G) :
    IsOfFinOrder g ∧ orderOf g ∣ Nat.card G ∧ g ^ Nat.card G = 1 :=
  ⟨isOfFinOrder_of_finite g, orderOf_dvd_natCard g, pow_card_eq_one'⟩

end Lagrange

/-- **The cosets of `{1, a}` are the sides of the square.** Of the eight
motions `1` and `a` keep the middle of the right side, `b` and `ba` carry it
to the upper side, `ab` and `aba` to the lower side, `bab` and `abab` to the
left side; and `b a`, `(ab) a`, `(bab) a` are the partners. -/
theorem square_cosets :
    (((1 : Equiv.Perm ℂ) 1 = 1 ∧ mirrorA 1 = 1) ∧
      (mirrorB 1 = I ∧ (mirrorB * mirrorA) 1 = I) ∧
      ((mirrorA * mirrorB) 1 = -I ∧ (mirrorA * mirrorB * mirrorA) 1 = -I) ∧
      ((mirrorB * mirrorA * mirrorB) 1 = -1 ∧
        (mirrorA * mirrorB * mirrorA * mirrorB) 1 = -1)) ∧
      mirrorB * mirrorA * mirrorB * mirrorA =
        mirrorA * mirrorB * mirrorA * mirrorB := by
  refine ⟨⟨⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · simp [mirrorA_apply]
  · simp [mirrorB_apply]
  · simp [(word_maps 1).1.2]
  · simp [(word_maps 1).1.1]
  · simp [(word_maps 1).2.1.1]
  · simp [(word_maps 1).2.1.2]
  · simp [(word_maps 1).2.2]
  · ext z
    rw [(word_maps z).2.2]
    simp only [Equiv.Perm.mul_apply, mirrorA_apply, mirrorB_apply, map_mul,
      map_neg, conj_I, conj_conj]
    linear_combination z * I_sq

/-! ## Permutations and their sign -/

section Sign

open Equiv

variable {n : ℕ}

/-- There are `n!` permutations of `n` things. -/
theorem permutation_count (n : ℕ) :
    Nat.card (Perm (Fin n)) = n.factorial := by
  rw [Nat.card_perm, Nat.card_fin]

/-- **The sign by pairs.** The product of the quotients
`(σ j - σ i) / (j - i)` over all pairs `i < j` is the sign of `σ`; it is
`(-1) ^ N`, where `N` is the number of inversions, that is of pairs `i < j`
with `σ j < σ i`. -/
theorem sign_formula (σ : Perm (Fin n)) :
    ((Perm.sign σ : ℤ) : ℚ) = ∏ j, ∏ i ∈ Finset.Iio j,
        ((σ j : ℚ) - (σ i : ℚ)) / ((j : ℚ) - (i : ℚ)) ∧
      Perm.sign σ = (-1) ^ (Finset.univ.filter
        fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  constructor
  · have h := Perm.prod_Iio_comp_eq_sign_mul_prod (R := ℚ) σ
      (f := fun i j => ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) (fun i j => by ring)
    simp only [Finset.prod_div_distrib]
    rw [h, mul_div_assoc, div_self, mul_one]
    refine Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have : i < j := Finset.mem_Iio.mp hi
    have : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast this
    exact sub_ne_zero.mpr this.ne'
  · rw [Perm.sign_eq_prod_prod_Ioi, Finset.prod_sigma']
    have h1 : ∏ p ∈ (Finset.univ : Finset (Fin n)).sigma
          (fun i => Finset.Ioi i), (if σ p.1 < σ p.2 then (1 : ℤˣ) else -1) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (if σ p.1 < σ p.2 then (1 : ℤˣ) else -1) := by
      refine Finset.prod_nbij' (fun p => (p.1, p.2)) (fun p => ⟨p.1, p.2⟩)
        ?_ ?_ ?_ ?_ ?_ <;> simp
    rw [h1, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const, Finset.filter_filter]
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    refine and_congr_right fun hp => ⟨fun h => lt_of_le_of_ne h ?_, le_of_lt⟩
    exact fun e => hp.ne (σ.injective e).symm

/-- The sign of a product is the product of the signs, and a swap has the
sign `-1`. -/
theorem sign_rules :
    (∀ σ τ : Perm (Fin n), Perm.sign (σ * τ) = Perm.sign σ * Perm.sign τ) ∧
      ∀ i j : Fin n, i ≠ j → Perm.sign (swap i j) = -1 :=
  ⟨Perm.sign_mul, fun _ _ h => Perm.sign_swap h⟩

/-- **The parity of a permutation is well defined.** Every permutation is a
product of swaps, and if it is a product of `k` swaps and also a product of
`l` swaps, then `k` and `l` are both even or both odd. -/
theorem swaps_parity (σ : Perm (Fin n)) :
    (∃ s : List (Perm (Fin n)), (∀ g ∈ s, g.IsSwap) ∧ s.prod = σ) ∧
      ∀ s t : List (Perm (Fin n)), (∀ g ∈ s, g.IsSwap) →
        (∀ g ∈ t, g.IsSwap) → s.prod = σ → t.prod = σ →
        (Even s.length ↔ Even t.length) := by
  refine ⟨?_, fun s t hs ht es et => ?_⟩
  · obtain ⟨s, h1, h2⟩ := (Perm.truncSwapFactors σ).out
    exact ⟨s, h2, h1⟩
  · have e : Perm.sign s.prod = Perm.sign t.prod := by rw [es, et]
    rw [Perm.sign_prod_list_swap hs, Perm.sign_prod_list_swap ht] at e
    rcases Nat.even_or_odd s.length with hs' | hs' <;>
      rcases Nat.even_or_odd t.length with ht' | ht'
    · exact iff_of_true hs' ht'
    · rw [hs'.neg_one_pow, ht'.neg_one_pow] at e
      exact absurd e (by decide)
    · rw [hs'.neg_one_pow, ht'.neg_one_pow] at e
      exact absurd e (by decide)
    · exact iff_of_false (Nat.not_even_iff_odd.mpr hs')
        (Nat.not_even_iff_odd.mpr ht')

/-- **The sign of a cycle.** Let `l` be a list of `m ≥ 1` different numbers.
The product of the `m - 1` swaps of neighbours in the list is the cycle that
carries each number of the list to the next one and the last to the first;
its sign is `(-1) ^ (m - 1)`. -/
theorem cycle_sign (l : List (Fin n)) (hl : l.Nodup) :
    (∀ (i : ℕ) (_ : i < l.length) (_ : (i + 1) % l.length < l.length),
        (List.zipWith swap l l.tail).prod l[i] = l[(i + 1) % l.length]) ∧
      (List.zipWith swap l l.tail).length = l.length - 1 ∧
      Perm.sign (List.zipWith swap l l.tail).prod =
        (-1) ^ (l.length - 1) := by
  refine ⟨fun i h _ => List.formPerm_apply_getElem l hl i h, by simp, ?_⟩
  have hk : (List.zipWith swap l l.tail).length = l.length - 1 := by simp
  rw [← hk]
  refine Perm.sign_prod_list_swap fun g hg => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  rw [List.getElem_zipWith, List.getElem_tail]
  refine ⟨_, _, ?_, rfl⟩
  intro e
  have := (hl.getElem_inj_iff).mp e
  omega

/-- For `n ≥ 2` the sign takes both values, and the permutations with the
sign `1`, the group `Aₙ`, are half of all: `n! / 2`. -/
theorem half_are_even (hn : 2 ≤ n) :
    Function.Surjective (Perm.sign : Perm (Fin n) → ℤˣ) ∧
      (∀ σ : Perm (Fin n), σ ∈ alternatingGroup (Fin n) ↔
        Perm.sign σ = 1) ∧
      2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨Perm.sign_surjective _, fun σ => Perm.mem_alternatingGroup, ?_⟩
  rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]

/-- The worked example: the permutation `1 → 3, 2 → 5, 3 → 1, 4 → 2, 5 → 4`
(here the numbers `0, …, 4`) has five inversions and the sign `-1`; it is the
product of the swap `(1 3)` and the cycle `(2 5 4)`, and its order is `6`. -/
theorem permutation_example (σ : Perm (Fin 5)) (h : ⇑σ = ![2, 4, 0, 1, 3]) :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        p.1 < p.2 ∧ σ p.2 < σ p.1).card = 5 ∧ Perm.sign σ = -1 ∧
      σ = swap 0 2 * (swap 1 4 * swap 4 3) ∧ orderOf σ = 6 := by
  have e : σ = swap 0 2 * (swap 1 4 * swap 4 3) := by
    ext i
    rw [h]
    revert i
    decide
  refine ⟨?_, ?_, e, ?_⟩
  · rw [h]; decide
  · rw [e]; decide
  · rw [orderOf_eq_iff (by norm_num), e]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide

end Sign

/-! ## Homomorphisms, kernels and quotient groups -/

section Homomorphisms

variable {G K : Type*} [Group G] [Group K]

/-- The definition of a homomorphism, `f (g h) = f g · f h`; it follows that
`f` carries `e` to `e` and inverses to inverses. -/
theorem hom_axioms (f : G → K) :
    ((∃ φ : G →* K, ⇑φ = f) ↔ ∀ g h, f (g * h) = f g * f h) ∧
      ((∀ g h, f (g * h) = f g * f h) →
        f 1 = 1 ∧ ∀ g, f g⁻¹ = (f g)⁻¹) := by
  have key : (∀ g h, f (g * h) = f g * f h) → ∃ φ : G →* K, ⇑φ = f :=
    fun h => ⟨MonoidHom.mk' f h, rfl⟩
  refine ⟨⟨?_, key⟩, fun h => ?_⟩
  · rintro ⟨φ, rfl⟩
    exact map_mul φ
  · obtain ⟨φ, rfl⟩ := key h
    exact ⟨map_one φ, map_inv φ⟩

/-- The kernel is the set of all `g` with `φ g = e`, the image is the set of
all values; both are subgroups, and the kernel is normal. -/
theorem kernel_and_image (φ : G →* K) :
    (φ.ker : Set G) = {g | φ g = 1} ∧ (φ.range : Set K) = {φ g | g : G} ∧
      φ.ker.Normal :=
  ⟨rfl, rfl, inferInstance⟩

/-- Two elements have the same image exactly when they lie in the same coset
of the kernel, and a homomorphism is one-to-one exactly when its kernel has
only the identity. -/
theorem same_image_iff (φ : G →* K) :
    (∀ g h, φ g = φ h ↔ g⁻¹ * h ∈ φ.ker) ∧
      (Function.Injective φ ↔ φ.ker = ⊥) := by
  refine ⟨fun g h => ?_, (MonoidHom.ker_eq_bot_iff φ).symm⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

/-- **When may cosets be multiplied?** The coset of `g h` depends only on the
cosets of `g` and `h` exactly when the subgroup is normal, that is when
`g k g⁻¹ ∈ H` for all `g ∈ G` and `k ∈ H`. -/
theorem coset_product_iff_normal (H : Subgroup G) :
    ((∀ g g' h h' : G, g⁻¹ * g' ∈ H → h⁻¹ * h' ∈ H →
      (g * h)⁻¹ * (g' * h') ∈ H) ↔ H.Normal) ∧
      (H.Normal ↔ ∀ g, ∀ k ∈ H, g * k * g⁻¹ ∈ H) := by
  have hn : H.Normal ↔ ∀ g, ∀ k ∈ H, g * k * g⁻¹ ∈ H :=
    ⟨fun h g k hk => h.conj_mem k hk g, fun h => ⟨fun k hk g => h g k hk⟩⟩
  refine ⟨⟨fun hw => ⟨fun k hk g => ?_⟩, fun hN g g' h h' hg hh => ?_⟩, hn⟩
  · have := hw 1 k g⁻¹ g⁻¹ (by simpa using hk) (by simp)
    simpa [mul_assoc] using this
  · have e : (g * h)⁻¹ * (g' * h') =
        h⁻¹ * (g⁻¹ * g') * h⁻¹⁻¹ * (h⁻¹ * h') := by group
    rw [e]
    exact mul_mem (hN.conj_mem _ hg _) hh

/-- **The quotient group.** For a normal subgroup the cosets are a group with
the product `(g H)(h H) = (g h) H`, and `g ↦ g H` is a homomorphism onto it
with the kernel `H`. -/
theorem quotient_group (H : Subgroup G) [H.Normal] :
    ∃ φ : G →* G ⧸ H, (∀ g, φ g = (g : G ⧸ H)) ∧ Function.Surjective φ ∧
      φ.ker = H :=
  ⟨QuotientGroup.mk' H, fun _ => rfl, QuotientGroup.mk'_surjective H,
    QuotientGroup.ker_mk' H⟩

/-- The definition of an isomorphism: a homomorphism that is one-to-one and
onto. -/
theorem isomorphism_axioms (f : G → K) : (∃ e : G ≃* K, ⇑e = f) ↔
    (∀ g h, f (g * h) = f g * f h) ∧ Function.Bijective f := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨map_mul e, e.bijective⟩
  · rintro ⟨h, hb⟩
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f h) hb, rfl⟩

/-- **The first isomorphism theorem.** The quotient by the kernel is the
image: the coset of `g` corresponds to `φ g`. -/
theorem first_isomorphism (φ : G →* K) :
    ∃ e : G ⧸ φ.ker ≃* φ.range, ∀ g : G, (e g : K) = φ g :=
  ⟨QuotientGroup.quotientKerEquivRange φ, fun _ => rfl⟩

/-- For a finite group, the number of elements is the number of elements of
the kernel times the number of elements of the image. -/
theorem kernel_times_image [Finite G] (φ : G →* K) :
    Nat.card G = Nat.card φ.ker * Nat.card φ.range :=
  (Subgroup.card_ker_mul_card_range φ).symm

end Homomorphisms

/-- **A subgroup that is not normal**: in the group of the square the mirror
`a` alone, `{1, a}`. The conjugate `b a b⁻¹` is the mirror in the vertical
axis, which is neither `1` nor `a`. -/
theorem one_mirror_not_normal :
    (∀ x y : ℝ, (mirrorB * mirrorA * mirrorB⁻¹) ⟨x, y⟩ = ⟨-x, y⟩) ∧
      ((Subgroup.zpowers mirrorA : Set (Equiv.Perm ℂ)) = {1, mirrorA}) ∧
      ¬ ((Subgroup.zpowers mirrorA).subgroupOf
        (Subgroup.closure {mirrorA, mirrorB})).Normal := by
  have hb : mirrorB⁻¹ = mirrorB :=
    inv_eq_of_mul_eq_one_left square_relations.2.1
  have ha2 : mirrorA ^ 2 = 1 := by rw [pow_two, square_relations.1]
  have h1 : ∀ x y : ℝ,
      (mirrorB * mirrorA * mirrorB⁻¹) ⟨x, y⟩ = ⟨-x, y⟩ := fun x y => by
    rw [hb]; exact (square_words x y).2.2.1.2
  have h2 : (Subgroup.zpowers mirrorA : Set (Equiv.Perm ℂ)) =
      {1, mirrorA} := by
    ext g
    constructor
    · intro hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, zpow_ofNat, ha2, one_zpow]
      · right
        rw [zpow_add_one, zpow_mul, zpow_ofNat, ha2, one_zpow, one_mul]
        rfl
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  refine ⟨h1, h2, fun hN => ?_⟩
  have sa : mirrorA ∈ Subgroup.closure {mirrorA, mirrorB} :=
    Subgroup.subset_closure (by simp)
  have sb : mirrorB ∈ Subgroup.closure {mirrorA, mirrorB} :=
    Subgroup.subset_closure (by simp)
  have h := hN.conj_mem ⟨mirrorA, sa⟩
    (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_zpowers mirrorA)) ⟨mirrorB, sb⟩
  rw [Subgroup.mem_subgroupOf] at h
  have h' : mirrorB * mirrorA * mirrorB⁻¹ ∈
      (Subgroup.zpowers mirrorA : Set (Equiv.Perm ℂ)) := h
  rw [h2] at h'
  have e := h1 2 1
  rcases h' with h' | h'
  · rw [h', Equiv.Perm.one_apply] at e
    norm_num [Complex.ext_iff] at e
  · rw [Set.mem_singleton_iff.mp h', (square_words 2 1).1.1] at e
    norm_num [Complex.ext_iff] at e

/-! ### Five homomorphisms -/

/-- Integers to residues: `k ↦ [k]` turns sums into sums, it is onto, and its
kernel consists of the multiples of `n`. -/
theorem residue_homomorphism (n : ℕ) :
    ∃ φ : ℤ →+ ZMod n, (∀ k : ℤ, φ k = k) ∧ Function.Surjective φ ∧
      ∀ k : ℤ, k ∈ φ.ker ↔ (n : ℤ) ∣ k :=
  ⟨Int.castAddHom (ZMod n), fun _ => rfl, ZMod.intCast_surjective, fun k =>
    AddMonoidHom.mem_ker.trans (ZMod.intCast_zmod_eq_zero_iff_dvd k n)⟩

/-- **The line is wound on the circle.** The map `t ↦ e ^ (i t)` turns sums
into products, it reaches every complex number of modulus `1`, and its kernel
consists of the multiples of `2π`. -/
theorem line_onto_circle :
    (∀ s t : ℝ, exp ((s + t) * I) = exp (s * I) * exp (t * I)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, exp (t * I) = z) ∧
      ∀ t : ℝ, exp (t * I) = 1 ↔ ∃ k : ℤ, t = 2 * Real.pi * k := by
  refine ⟨fun s t => by rw [add_mul, exp_add], fun z hz => ⟨arg z, ?_⟩,
    fun t => ?_⟩
  · have h := norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul] at h
  · rw [exp_eq_one_iff]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : (t : ℂ) = 2 * Real.pi * k := by
        apply mul_right_cancel₀ I_ne_zero
        linear_combination h
      exact_mod_cast h1
    · rw [h]
      push_cast
      ring

/-- The determinant is a homomorphism from the invertible matrices onto the
numbers other than zero; its kernel consists of the matrices of
determinant one. -/
theorem determinant_homomorphism (n : ℕ) [NeZero n] :
    ∃ φ : Matrix.GeneralLinearGroup (Fin n) ℝ →* ℝˣ,
      (∀ A, (φ A : ℝ) = Matrix.det (A : Matrix (Fin n) (Fin n) ℝ)) ∧
        Function.Surjective φ ∧
        ∀ A, A ∈ φ.ker ↔ Matrix.det (A : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  refine ⟨Matrix.GeneralLinearGroup.det, fun _ => rfl,
    Matrix.GeneralLinearGroup.det_surjective, fun A => ?_⟩
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-! ### The parity of mirrors -/

/-- The mirror in the line through the point `p` that makes the angle `α`
with the real axis, `z ↦ p + e^{2iα} conj (z - p)`. -/
noncomputable def mirrorAt (p : ℂ) (α : ℝ) : Equiv.Perm ℂ where
  toFun z := p + mirror α (z - p)
  invFun z := p + mirror α (z - p)
  left_inv z := by
    have h : mirror α (mirror α (z - p)) = z - p := (mirror α).left_inv _
    change p + mirror α (p + mirror α (z - p) - p) = z
    rw [add_sub_cancel_left, h, add_sub_cancel]
  right_inv z := by
    have h : mirror α (mirror α (z - p)) = z - p := (mirror α).left_inv _
    change p + mirror α (p + mirror α (z - p) - p) = z
    rw [add_sub_cancel_left, h, add_sub_cancel]

private lemma mirrorAt_apply (p : ℂ) (α : ℝ) (z : ℂ) :
    mirrorAt p α z = p + exp (2 * α * I) * conj (z - p) := rfl

/-- An even number of mirrors gives a map `z ↦ u z + c`, an odd number gives
`z ↦ u z̄ + c`, with `|u| = 1` in both cases. -/
theorem mirrors_formula (L : List (ℂ × ℝ)) : ∃ u c : ℂ, ‖u‖ = 1 ∧ ∀ z,
    (L.map fun m => mirrorAt m.1 m.2).prod z =
      if Even L.length then u * z + c else u * conj z + c := by
  induction L with
  | nil => exact ⟨1, 0, by simp, fun z => by simp⟩
  | cons m L ih =>
    obtain ⟨u, c, hu, h⟩ := ih
    have hn : ‖exp (2 * m.2 * I)‖ = 1 := by
      have e : (2 * m.2 * I : ℂ) = ((2 * m.2 : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [e, norm_exp_ofReal_mul_I]
    refine ⟨exp (2 * m.2 * I) * conj u,
      m.1 + exp (2 * m.2 * I) * conj (c - m.1), ?_, fun z => ?_⟩
    · rw [norm_mul, hn, one_mul, norm_conj, hu]
    · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, h,
        mirrorAt_apply, List.length_cons]
      by_cases he : Even L.length
      · have ho : ¬ Even (L.length + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr he
        rw [ite_eq_left he, ite_eq_right ho]
        simp only [map_sub, map_add, map_mul]
        ring
      · rw [ite_eq_right he, ite_eq_left (Nat.even_add_one.mpr he)]
        simp only [map_sub, map_add, map_mul, conj_conj]
        ring

private lemma two_forms (u v c d : ℂ) (hu : ‖u‖ = 1) :
    ¬ ∀ z : ℂ, u * z + c = v * conj z + d := by
  intro H
  have h0 := H 0
  have h1 := H 1
  have h2 := H I
  simp only [map_zero, map_one, conj_I, mul_zero, zero_add,
    mul_one] at h0 h1 h2
  have e1 : u = v := by linear_combination h1 - h0
  have e2 : u * (2 * I) = 0 := by
    rw [← e1] at h2
    linear_combination h2 - h0
  have : u ≠ 0 := by
    rintro rfl
    simp at hu
  simp [this] at e2

/-- **At most three mirrors.** Every distance-preserving map of the plane is
a product of at most three mirrors. -/
theorem three_mirrors (f : ℂ ≃ᵢ ℂ) : ∃ L : List (ℂ × ℝ), L.length ≤ 3 ∧
    f.toEquiv = (L.map fun m => mirrorAt m.1 m.2).prod := by
  -- a translation is a product of two parallel mirrors
  have trans : ∀ c : ℂ, ∃ β : ℝ, ∀ z,
      mirrorAt (c / 2) β (mirrorAt 0 β z) = z + c := by
    intro c
    refine ⟨arg c + Real.pi / 2, fun z => ?_⟩
    have hc : exp (2 * arg c * I) * conj c = c := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I c]
      conv_rhs => rw [← norm_mul_exp_arg_mul_I c]
      rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
      have : exp (2 * (arg (‖c‖ * exp (arg c * I))) * I) =
          exp (arg c * I) * exp (arg c * I) := by
        rw [norm_mul_exp_arg_mul_I, ← exp_add]; congr 1; ring
      rw [this]
      have e : exp (arg c * I) * exp (arg c * -I) = 1 := by
        rw [← exp_add, mul_neg, add_neg_cancel, exp_zero]
      linear_combination (‖c‖ * exp (arg c * I)) * e
    have he : exp (2 * ((arg c + Real.pi / 2 : ℝ) : ℂ) * I) =
        -exp (2 * arg c * I) := by
      have : (2 * ((arg c + Real.pi / 2 : ℝ) : ℂ) * I) =
          2 * arg c * I + Real.pi * I := by push_cast; ring
      rw [this, exp_add, exp_pi_mul_I, mul_neg_one]
    have h1 : exp (2 * arg c * I) * conj (exp (2 * arg c * I)) = 1 := by
      rw [← exp_conj, ← exp_add]
      simp only [map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg,
        add_neg_cancel, exp_zero]
    rw [mirrorAt_apply, mirrorAt_apply, he]
    simp only [sub_zero, zero_add, map_sub, map_mul, map_neg, conj_conj,
      map_div₀, map_ofNat]
    linear_combination z * h1 + hc / 2
  obtain ⟨u, hu, h | h⟩ := motion_form f
  · by_cases h1 : u = 1
    · obtain ⟨β, hβ⟩ := trans (f 0)
      refine ⟨[(f 0 / 2, β), (0, β)], by simp, Equiv.ext fun z => ?_⟩
      have e : f z = z + f 0 := by rw [h z, h1, one_mul]
      simpa [hβ] using e
    · -- a rotation about the point `c / (1 - u)`
      have h1' : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      refine ⟨[(f 0 / (1 - u), arg u / 2), (f 0 / (1 - u), 0)], by simp,
        Equiv.ext fun z => ?_⟩
      have hue : exp (2 * ((arg u / 2 : ℝ) : ℂ) * I) = u := by
        have e : (2 * ((arg u / 2 : ℝ) : ℂ) * I) = arg u * I := by
          push_cast; ring
        have := norm_mul_exp_arg_mul_I u
        rw [e]
        rwa [hu, ofReal_one, one_mul] at this
      have e : f z = f 0 / (1 - u) + u * (z - f 0 / (1 - u)) := by
        rw [h z]; field_simp; ring
      push_cast at hue
      simpa [mirrorAt_apply, hue] using e
  · obtain ⟨β, hβ⟩ := trans (f 0)
    refine ⟨[(f 0 / 2, β), (0, β), (0, arg u / 2)], by simp,
      Equiv.ext fun z => ?_⟩
    have hue : exp (2 * ((arg u / 2 : ℝ) : ℂ) * I) = u := by
      have e : (2 * ((arg u / 2 : ℝ) : ℂ) * I) = arg u * I := by
        push_cast; ring
      have := norm_mul_exp_arg_mul_I u
      rw [e]
      rwa [hu, ofReal_one, one_mul] at this
    have e : f z = mirrorAt 0 (arg u / 2) z + f 0 := by
      rw [h z, mirrorAt_apply, hue]; simp
    simpa [hβ] using e

open Classical in
/-- **The parity of mirrors is a homomorphism.** There is a homomorphism `ε`
from the group of all distance-preserving maps of the plane to `{1, -1}` with
`ε f = (-1) ^ k` whenever `f` is a product of `k` mirrors. In particular the
parity of the number of mirrors does not depend on the way `f` is written.
The kernel of `ε` consists of the products of two mirrors. -/
theorem mirror_parity : ∃ ε : (ℂ ≃ᵢ ℂ) →* ℤˣ,
    (∀ (f : ℂ ≃ᵢ ℂ) (L : List (ℂ × ℝ)),
      f.toEquiv = (L.map fun m => mirrorAt m.1 m.2).prod →
        ε f = (-1) ^ L.length) ∧
    ∀ f : ℂ ≃ᵢ ℂ, f ∈ ε.ker ↔ ∃ p q : ℂ, ∃ α β : ℝ,
      f.toEquiv = mirrorAt q β * mirrorAt p α := by
  suffices h : ∃ ε : (ℂ ≃ᵢ ℂ) →* ℤˣ, ∀ (f : ℂ ≃ᵢ ℂ) (L : List (ℂ × ℝ)),
      f.toEquiv = (L.map fun m => mirrorAt m.1 m.2).prod →
        ε f = (-1) ^ L.length by
    obtain ⟨ε, h⟩ := h
    refine ⟨ε, h, fun f => ⟨fun hf => ?_, ?_⟩⟩
    · obtain ⟨L, hL, e⟩ := three_mirrors f
      have h1 := h f L e
      rw [MonoidHom.mem_ker.mp hf] at h1
      match L, hL, e, h1 with
      | [], _, e, _ =>
        refine ⟨0, 0, 0, 0, ?_⟩
        rw [e]
        ext z
        simp [mirrorAt_apply]
      | [_], _, _, h1 =>
        exact absurd h1 (by change ¬ (1 : ℤˣ) = (-1) ^ 1; decide)
      | [m, m'], _, e, _ => exact ⟨m'.1, m.1, m'.2, m.2, by simpa using e⟩
      | [_, _, _], _, _, h1 =>
        exact absurd h1 (by change ¬ (1 : ℤˣ) = (-1) ^ 3; decide)
    · rintro ⟨p, q, α, β, e⟩
      have := h f [(q, β), (p, α)] (by simpa using e)
      rw [MonoidHom.mem_ker, this]
      change (-1 : ℤˣ) ^ 2 = 1
      decide
  let P : (ℂ ≃ᵢ ℂ) → Prop := fun f => ∃ u c : ℂ, ‖u‖ = 1 ∧
    ∀ z, f z = u * z + c
  let Q : (ℂ ≃ᵢ ℂ) → Prop := fun f => ∃ u c : ℂ, ‖u‖ = 1 ∧
    ∀ z, f z = u * conj z + c
  have hPQ : ∀ f, P f ∨ Q f := fun f => by
    obtain ⟨u, hu, h | h⟩ := motion_form f
    · exact Or.inl ⟨u, f 0, hu, h⟩
    · exact Or.inr ⟨u, f 0, hu, h⟩
  have hn : ∀ f, Q f → ¬ P f := by
    rintro f ⟨v, d, -, hv⟩ ⟨u, c, hu, h⟩
    exact two_forms u v c d hu fun z => by rw [← h, ← hv]
  have pp : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨u, c, hu, hf⟩ ⟨v, d, hv, hg⟩
    refine ⟨u * v, u * d + c, by rw [norm_mul, hu, hv, one_mul], fun z => ?_⟩
    rw [IsometryEquiv.mul_apply, hg, hf]; ring
  have pq : ∀ f g, P f → Q g → Q (f * g) := by
    rintro f g ⟨u, c, hu, hf⟩ ⟨v, d, hv, hg⟩
    refine ⟨u * v, u * d + c, by rw [norm_mul, hu, hv, one_mul], fun z => ?_⟩
    rw [IsometryEquiv.mul_apply, hg, hf]; ring
  have qp : ∀ f g, Q f → P g → Q (f * g) := by
    rintro f g ⟨u, c, hu, hf⟩ ⟨v, d, hv, hg⟩
    refine ⟨u * conj v, u * conj d + c,
      by rw [norm_mul, norm_conj, hu, hv, one_mul], fun z => ?_⟩
    rw [IsometryEquiv.mul_apply, hg, hf, map_add, map_mul]; ring
  have qq : ∀ f g, Q f → Q g → P (f * g) := by
    rintro f g ⟨u, c, hu, hf⟩ ⟨v, d, hv, hg⟩
    refine ⟨u * conj v, u * conj d + c,
      by rw [norm_mul, norm_conj, hu, hv, one_mul], fun z => ?_⟩
    rw [IsometryEquiv.mul_apply, hg, hf, map_add, map_mul, conj_conj]; ring
  refine ⟨MonoidHom.mk' (fun f => if P f then 1 else -1) fun f g => ?_, ?_⟩
  · rcases hPQ f with hf | hf <;> rcases hPQ g with hg | hg
    · rw [ite_eq_left hf, ite_eq_left hg, ite_eq_left (pp f g hf hg)]; rfl
    · rw [ite_eq_left hf, ite_eq_right (hn g hg),
        ite_eq_right (hn _ (pq f g hf hg))]; rfl
    · rw [ite_eq_right (hn f hf), ite_eq_left hg,
        ite_eq_right (hn _ (qp f g hf hg))]; rfl
    · rw [ite_eq_right (hn f hf), ite_eq_right (hn g hg),
        ite_eq_left (qq f g hf hg)]; rfl
  · intro f L hL
    obtain ⟨u, c, hu, h⟩ := mirrors_formula L
    have hf : ∀ z, f z = if Even L.length then u * z + c
        else u * conj z + c := fun z => by
      rw [← h z, ← hL]; rfl
    change (if P f then (1 : ℤˣ) else -1) = (-1) ^ L.length
    by_cases he : Even L.length
    · simp only [ite_eq_left he] at hf
      rw [ite_eq_left ⟨u, c, hu, hf⟩, he.neg_one_pow]
    · simp only [ite_eq_right he] at hf
      rw [ite_eq_right (hn f ⟨u, c, hu, hf⟩),
        (Nat.not_even_iff_odd.mp he).neg_one_pow]

/-! ## Groups in action: orbit and stabilizer -/

/-- The definition of an action: `e` moves nothing, and `g h` moves a point
as first `h`, then `g`. An action is the same as a homomorphism from `G` to
the permutations of `X`. -/
theorem action_axioms {G X : Type*} [Group G] (s : G → X → X) :
    ((∃ i : MulAction G X, ∀ g x, i.smul g x = s g x) ↔
      (∀ x, s 1 x = x) ∧ ∀ g h x, s (g * h) x = s g (s h x)) ∧
      ((∃ i : MulAction G X, ∀ g x, i.smul g x = s g x) ↔
        ∃ φ : G →* Equiv.Perm X, ∀ g x, φ g x = s g x) := by
  have key : (∃ i : MulAction G X, ∀ g x, i.smul g x = s g x) ↔
      (∀ x, s 1 x = x) ∧ ∀ g h x, s (g * h) x = s g (s h x) := by
    constructor
    · rintro ⟨i, hi⟩
      have h : ∀ (g : G) (x : X), g • x = s g x := hi
      exact ⟨fun x => by rw [← h, one_smul],
        fun g h' x => by rw [← h, ← h, ← h, mul_smul]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨{ smul := s, one_smul := h1, mul_smul := h2 }, fun _ _ => rfl⟩
  refine ⟨key, fun ⟨i, hi⟩ => ?_, fun ⟨φ, hφ⟩ => key.mpr ⟨fun x => ?_,
    fun g h x => ?_⟩⟩
  · exact ⟨MulAction.toPermHom G X, hi⟩
  · rw [← hφ, map_one, Equiv.Perm.one_apply]
  · rw [← hφ, ← hφ, ← hφ, map_mul, Equiv.Perm.mul_apply]

section Action

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Orbits are a partition.** The orbit of `x` is the set of the points
`g x`, the stabilizer the subgroup of the `g` with `g x = x`. Every point lies
in its own orbit, and two orbits are equal or have no common point. -/
theorem orbits_partition (x y : X) :
    (MulAction.orbit G x = {z | ∃ g : G, g • x = z} ∧
      (MulAction.stabilizer G x : Set G) = {g | g • x = x}) ∧
    x ∈ MulAction.orbit G x ∧
      (MulAction.orbit G x = MulAction.orbit G y ∨
        MulAction.orbit G x ∩ MulAction.orbit G y = ∅) := by
  refine ⟨⟨rfl, rfl⟩, MulAction.mem_orbit_self x, ?_⟩
  rcases MulAction.orbit.eq_or_disjoint (G := G) x y with h | h
  · exact Or.inl h
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mp h)

/-- **Orbit and stabilizer.** Two elements carry `x` to the same place exactly
when they lie in the same coset of the stabilizer; for a finite group the
number of places times the number of elements that keep `x` is the number of
elements of the group. -/
theorem orbit_stabilizer (x : X) :
    (∀ g h : G, g • x = h • x ↔ g⁻¹ * h ∈ MulAction.stabilizer G x) ∧
      (Finite G → Nat.card G = Nat.card (MulAction.orbit G x) *
        Nat.card (MulAction.stabilizer G x)) := by
  refine ⟨fun g h => ?_, fun _ => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
  · rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x).symm

end Action

/-! ### The rotations of the cube

The cube is the set of the points with `|x|, |y|, |z| ≤ 1`. -/

open Matrix in
/-- The six integer vectors of length one: the middles of the faces. -/
def faces : Finset (Fin 3 → ℤ) :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}

open Matrix in
/-- The matrix with three given rows. -/
private def rows : (Fin 3 → ℤ) × (Fin 3 → ℤ) × (Fin 3 → ℤ) ↪
    Matrix (Fin 3) (Fin 3) ℤ :=
  ⟨fun r => ![r.1, r.2.1, r.2.2], fun _ _ h =>
    Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))⟩

open Matrix in
/-- The rotations of the cube: rows from `faces`, orthogonal to each other,
determinant one. -/
def cube : Finset (Matrix (Fin 3) (Fin 3) ℤ) :=
  ((faces ×ˢ faces ×ˢ faces).map rows).filter
    fun M => M * Mᵀ = 1 ∧ M.det = 1

open Matrix in
/-- The set `cube` consists of all integer matrices `M` with `M Mᵀ = 1` and
`det M = 1`, and it has 24 elements. -/
theorem cube_rotations :
    (∀ M : Matrix (Fin 3) (Fin 3) ℤ, M ∈ cube ↔ M * Mᵀ = 1 ∧ M.det = 1) ∧
      cube.card = 24 := by
  constructor
  · have hrow : ∀ v : Fin 3 → ℤ, v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 →
        v ∈ faces := by
      intro v hv
      have b0 : v 0 ≤ 1 ∧ -1 ≤ v 0 := by constructor <;> nlinarith
      have b1 : v 1 ≤ 1 ∧ -1 ≤ v 1 := by constructor <;> nlinarith
      have b2 : v 2 ≤ 1 ∧ -1 ≤ v 2 := by constructor <;> nlinarith
      have e : v = ![v 0, v 1, v 2] := by
        ext i; fin_cases i <;> rfl
      rw [e]
      obtain ⟨b0, b0'⟩ := b0
      obtain ⟨b1, b1'⟩ := b1
      obtain ⟨b2, b2'⟩ := b2
      generalize v 0 = x at *
      generalize v 1 = y at *
      generalize v 2 = z at *
      interval_cases x <;> interval_cases y <;> interval_cases z <;>
        first | (exfalso; revert hv; decide) | decide
    intro M
    rw [cube, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨hM, -⟩
    have hd : ∀ i, M i 0 * M i 0 + M i 1 * M i 1 + M i 2 * M i 2 = 1 := by
      intro i
      have := congrFun (congrFun hM i) i
      rwa [Matrix.mul_apply, Fin.sum_univ_three, one_apply_eq] at this
    refine Finset.mem_map.mpr ⟨(M 0, M 1, M 2), ?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨hrow _ (hd 0), hrow _ (hd 1), hrow _ (hd 2)⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
  · decide +kernel

open Matrix in
/-- **A rotation of the cube is a matrix from `cube`.** Let `M` be a real
matrix with `M Mᵀ = 1` and `det M = 1`. It carries the points with
`|x|, |y|, |z| ≤ 1` to such points exactly when its entries are integers. -/
theorem cube_matrices (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M * Mᵀ = 1 ∧ M.det = 1 ∧
      ∀ v : Fin 3 → ℝ, (∀ i, |v i| ≤ 1) → ∀ i, |(M *ᵥ v) i| ≤ 1) ↔
      ∃ N ∈ cube, M = N.map (Int.cast : ℤ → ℝ) := by
  have hmap : ∀ N : Matrix (Fin 3) (Fin 3) ℤ,
      N.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix N :=
    fun N => rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    -- the sum of the absolute values in a row is at most one
    have hs : ∀ i, |M i 0| + |M i 1| + |M i 2| ≤ 1 := by
      intro i
      have h := h3 (fun j => if 0 ≤ M i j then 1 else -1)
        (fun j => by split_ifs <;> simp) i
      have e : ∀ x : ℝ, x * (if 0 ≤ x then 1 else -1) = |x| := by
        intro x
        split_ifs with hx
        · rw [mul_one, abs_of_nonneg hx]
        · rw [mul_neg_one, abs_of_neg (not_le.mp hx)]
      rw [mulVec, dotProduct, Fin.sum_univ_three, e, e, e] at h
      exact (le_abs_self _).trans h
    -- and the sum of the squares is one
    have hq : ∀ i, M i 0 ^ 2 + M i 1 ^ 2 + M i 2 ^ 2 = 1 := by
      intro i
      have h := congrFun (congrFun h1 i) i
      rw [Matrix.mul_apply, Fin.sum_univ_three, one_apply_eq] at h
      simpa [pow_two] using h
    -- so every entry is `0`, `1` or `-1`
    have hz : ∀ i j, ∃ k : ℤ, M i j = k := by
      intro i
      have b0 := abs_nonneg (M i 0)
      have b1 := abs_nonneg (M i 1)
      have b2 := abs_nonneg (M i 2)
      have s0 := sq_abs (M i 0)
      have s1 := sq_abs (M i 1)
      have s2 := sq_abs (M i 2)
      have hs' := hs i
      have hq' := hq i
      have one : ∀ x : ℝ, |x| * (1 - |x|) = 0 → ∃ k : ℤ, x = k := by
        intro x hx
        rcases mul_eq_zero.mp hx with hx | hx
        · exact ⟨0, by simpa using hx⟩
        · have : |x| = 1 := by linarith
          rcases (abs_eq zero_le_one).mp this with rfl | rfl
          · exact ⟨1, by simp⟩
          · exact ⟨-1, by simp⟩
      intro j
      apply one
      fin_cases j
      · change |M i 0| * (1 - |M i 0|) = 0
        nlinarith [mul_nonneg b0 b1, mul_nonneg b0 b2, mul_nonneg b1 b2]
      · change |M i 1| * (1 - |M i 1|) = 0
        nlinarith [mul_nonneg b0 b1, mul_nonneg b0 b2, mul_nonneg b1 b2]
      · change |M i 2| * (1 - |M i 2|) = 0
        nlinarith [mul_nonneg b0 b1, mul_nonneg b0 b2, mul_nonneg b1 b2]
    choose N hN using hz
    have hMN : M = Matrix.map (Matrix.of N) (Int.cast : ℤ → ℝ) := by
      ext i j
      exact hN i j
    refine ⟨Matrix.of N, (cube_rotations.1 _).mpr ⟨?_, ?_⟩, hMN⟩
    · have inj : Function.Injective
          (fun A : Matrix (Fin 3) (Fin 3) ℤ => A.map (Int.cast : ℤ → ℝ)) :=
        Matrix.map_injective Int.cast_injective
      apply inj
      change (Matrix.of N * (Matrix.of N)ᵀ).map (Int.cast : ℤ → ℝ) =
        (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)
      rw [hmap, hmap, map_mul, map_one, ← hmap, ← hmap, transpose_map,
        ← hMN, h1]
    · have e : ((Matrix.of N).det : ℝ) = 1 := by
        rw [← h2, hMN]
        exact (Int.castRingHom ℝ).map_det (Matrix.of N)
      exact_mod_cast e
  · rintro ⟨N, hN, rfl⟩
    obtain ⟨h1, h2⟩ := (cube_rotations.1 N).mp hN
    refine ⟨?_, ?_, fun v hv i => ?_⟩
    · rw [← transpose_map, hmap, hmap, ← map_mul, h1, map_one]
    · have e := (Int.castRingHom ℝ).map_det N
      rw [h2, map_one] at e
      exact e.symm
    · have hrow : N i ∈ faces := by
        rw [cube, Finset.mem_filter, Finset.mem_map] at hN
        obtain ⟨⟨r, hr, rfl⟩, -⟩ := hN
        simp only [Finset.mem_product] at hr
        fin_cases i
        exacts [hr.1, hr.2.1, hr.2.2]
      rw [mulVec, dotProduct, Fin.sum_univ_three]
      simp only [map_apply]
      have hv0 := hv 0
      have hv1 := hv 1
      have hv2 := hv 2
      simp only [faces, Finset.mem_insert, Finset.mem_singleton] at hrow
      rcases hrow with h | h | h | h | h | h <;> rw [h] <;>
        simpa using by assumption

open Matrix in
/-- **Three ways to count to 24.** The centre of a face goes to 6 places and
4 rotations keep it; a corner goes to 8 places and 3 rotations keep it; the
middle of an edge goes to 12 places and 2 rotations keep it. -/
theorem cube_three_counts :
    ((cube.image fun M => M *ᵥ ![1, 0, 0]).card = 6 ∧
      (cube.filter fun M => M *ᵥ ![1, 0, 0] = ![1, 0, 0]).card = 4) ∧
    ((cube.image fun M => M *ᵥ ![1, 1, 1]).card = 8 ∧
      (cube.filter fun M => M *ᵥ ![1, 1, 1] = ![1, 1, 1]).card = 3) ∧
    ((cube.image fun M => M *ᵥ ![1, 1, 0]).card = 12 ∧
      (cube.filter fun M => M *ᵥ ![1, 1, 0] = ![1, 1, 0]).card = 2) := by
  decide +kernel

open Matrix in
/-- The corners of the cube, the places of the corner `(1, 1, 1)`. -/
def cornerPoints : Finset (Fin 3 → ℤ) := cube.image fun M => M *ᵥ ![1, 1, 1]

open Matrix in
/-- The middles of the edges, the places of the point `(1, 1, 0)`. -/
def edgePoints : Finset (Fin 3 → ℤ) := cube.image fun M => M *ᵥ ![1, 1, 0]

open Matrix in
/-- **The same number by axes.** Besides the identity there are 9 rotations
that keep the middle of a face, 8 that keep a corner and 6 that keep the
middle of an edge, no rotation is counted twice, and these are all:
`1 + 9 + 8 + 6 = 24`. -/
theorem cube_by_axes :
    ((cube.filter fun M => M ≠ 1 ∧ ∃ v ∈ faces, M *ᵥ v = v).card = 9 ∧
      (cube.filter fun M => M ≠ 1 ∧ ∃ v ∈ cornerPoints, M *ᵥ v = v).card = 8 ∧
      (cube.filter fun M => M ≠ 1 ∧ ∃ v ∈ edgePoints, M *ᵥ v = v).card = 6) ∧
    ∀ M ∈ cube, M = 1 ∨ (∃ v ∈ faces, M *ᵥ v = v) ∨
      (∃ v ∈ cornerPoints, M *ᵥ v = v) ∨ ∃ v ∈ edgePoints, M *ᵥ v = v := by
  decide +kernel

/-! ### The four space diagonals -/

open Matrix in
/-- One end of each of the four space diagonals. -/
def diagonal : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]]

open Matrix in
/-- The number of the diagonal to which `M` carries the diagonal `i`. -/
private def carried (M : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 4) : Fin 4 :=
  if M *ᵥ diagonal i = diagonal 0 ∨ M *ᵥ diagonal i = -diagonal 0 then 0
  else if M *ᵥ diagonal i = diagonal 1 ∨ M *ᵥ diagonal i = -diagonal 1 then 1
  else if M *ᵥ diagonal i = diagonal 2 ∨ M *ᵥ diagonal i = -diagonal 2 then 2
  else 3

open Matrix in
private lemma carried_spec : ∀ M ∈ cube, ∀ i,
    M *ᵥ diagonal i = diagonal (carried M i) ∨
      M *ᵥ diagonal i = -diagonal (carried M i) := by
  decide +kernel

private lemma diagonal_distinct : ∀ i j : Fin 4,
    diagonal i = diagonal j ∨ diagonal i = -diagonal j → i = j := by
  decide

open Matrix in
private lemma only_identity :
    ∀ M ∈ cube, (∀ i, carried M i = i) → M = 1 := by
  decide +kernel

open Matrix in
private lemma mem_rotation (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M ∈ specialOrthogonalGroup (Fin 3) ℤ ↔ M ∈ cube := by
  rw [cube_rotations.1, mem_specialOrthogonalGroup_iff,
    mem_orthogonalGroup_iff]

open Matrix in
/-- **The rotations of the cube are the permutations of its diagonals.** The
group of the 24 rotations is isomorphic to `S₄`: the rotation `M` carries the
diagonal number `i` to the diagonal number `e M i`, possibly turned over. -/
theorem cube_is_S4 :
    ∃ e : specialOrthogonalGroup (Fin 3) ℤ ≃* Equiv.Perm (Fin 4),
      ∀ M i, M.1 *ᵥ diagonal i = diagonal (e M i) ∨
        M.1 *ᵥ diagonal i = -diagonal (e M i) := by
  have hc : ∀ M : specialOrthogonalGroup (Fin 3) ℤ, M.1 ∈ cube := fun M =>
    (mem_rotation M.1).mp M.2
  let F : specialOrthogonalGroup (Fin 3) ℤ →* Function.End (Fin 4) :=
    { toFun := fun M => carried M.1
      map_one' := by
        funext i
        change carried 1 i = i
        revert i
        decide
      map_mul' := fun M N => by
        funext i
        change carried (M.1 * N.1) i = carried M.1 (carried N.1 i)
        apply diagonal_distinct
        have h1 := carried_spec _ (hc (M * N)) i
        change (M.1 * N.1) *ᵥ _ = diagonal (carried (M.1 * N.1) i) ∨
          (M.1 * N.1) *ᵥ _ = -diagonal (carried (M.1 * N.1) i) at h1
        rw [← mulVec_mulVec] at h1
        have h2 := carried_spec _ (hc N) i
        have h3 := carried_spec _ (hc M) (carried N.1 i)
        rcases h2 with h2 | h2
        · rw [h2] at h1
          rcases h3 with h3 | h3 <;> rw [h3] at h1 <;> rcases h1 with h1 | h1
          · exact Or.inl h1.symm
          · exact Or.inr (by rw [h1, neg_neg])
          · exact Or.inr h1.symm
          · exact Or.inl (neg_injective h1).symm
        · rw [h2, mulVec_neg] at h1
          rcases h3 with h3 | h3 <;> rw [h3] at h1 <;> rcases h1 with h1 | h1
          · exact Or.inr h1.symm
          · exact Or.inl (neg_injective h1).symm
          · exact Or.inl (by rw [← h1, neg_neg])
          · exact Or.inr (neg_injective h1).symm }
  have hinj : Function.Injective F.toHomPerm := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro M hM
    rw [MonoidHom.mem_ker] at hM
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    refine only_identity _ (hc M) fun i => ?_
    exact congrArg (fun g : Equiv.Perm (Fin 4) => g i) hM
  have hcard : Nat.card (specialOrthogonalGroup (Fin 3) ℤ) = 24 := by
    have e : Nat.card (specialOrthogonalGroup (Fin 3) ℤ) = Nat.card cube :=
      Nat.card_congr (Equiv.subtypeEquivRight mem_rotation)
    rw [e, Nat.card_eq_fintype_card, Fintype.card_coe, cube_rotations.2]
  have hfin : Finite (specialOrthogonalGroup (Fin 3) ℤ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hbij : Function.Bijective F.toHomPerm := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [hcard, Nat.card_perm, Nat.card_fin]
    rfl
  exact ⟨MulEquiv.ofBijective _ hbij, fun M i => carried_spec _ (hc M) i⟩

/-! ## Rings and fields: residues -/

/-- The definition of a commutative ring: a sum `s` and a product `p`; the
sum makes a commutative group, the product is associative and commutative
and has a unit, and `a (b + c) = a b + a c`. -/
theorem ring_axioms {R : Type*} (s p : R → R → R) :
    (∃ i : CommRing R, (∀ a b, i.add a b = s a b) ∧
      ∀ a b, i.mul a b = p a b) ↔
      ((∀ a b c, s (s a b) c = s a (s b c)) ∧ (∀ a b, s a b = s b a) ∧
        ∃ z, (∀ a, s z a = a) ∧ ∀ a, ∃ b, s a b = z) ∧
      ((∀ a b c, p (p a b) c = p a (p b c)) ∧ (∀ a b, p a b = p b a) ∧
        ∃ e, ∀ a, p e a = a) ∧
      ∀ a b c, p a (s b c) = s (p a b) (p a c) := by
  constructor
  · rintro ⟨i, hs, hp⟩
    have hs' : ∀ a b : R, a + b = s a b := hs
    have hp' : ∀ a b : R, a * b = p a b := hp
    refine ⟨⟨fun a b c => ?_, fun a b => ?_, 0, fun a => ?_, fun a =>
      ⟨-a, ?_⟩⟩, ⟨fun a b c => ?_, fun a b => ?_, 1, fun a => ?_⟩,
      fun a b c => ?_⟩ <;> simp only [← hs', ← hp'] <;> ring
  · rintro ⟨⟨h1, h2, z, h3, h4⟩, ⟨h5, h6, e, h7⟩, h8⟩
    choose neg hneg using h4
    let _ : Add R := ⟨s⟩
    let _ : Mul R := ⟨p⟩
    let _ : Neg R := ⟨neg⟩
    let _ : Zero R := ⟨z⟩
    let _ : One R := ⟨e⟩
    exact ⟨CommRing.ofMinimalAxioms h1 h3
      (fun a => (h2 _ _).trans (hneg a)) h5 h6 h7 h8,
      fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The ring of residues.** The classes modulo `n`, with the sum
`[a] + [b] = [a + b]` and the product `[a] [b] = [a b]`, are a commutative
ring. -/
theorem residues_ring (n : ℕ) :
    ∃ i : CommRing (ZMod n), ∀ a b : ℤ,
      i.add (a : ZMod n) b = ((a + b : ℤ) : ZMod n) ∧
        i.mul (a : ZMod n) b = ((a * b : ℤ) : ZMod n) :=
  ⟨inferInstance, fun a b => ⟨(Int.cast_add a b).symm,
    (Int.cast_mul a b).symm⟩⟩

/-- The definition of a field: a commutative ring in which `1 ≠ 0` and every
`a ≠ 0` has an inverse. -/
theorem field_axioms {R : Type*} [CommRing R] :
    IsField R ↔ (1 : R) ≠ 0 ∧ ∀ a : R, a ≠ 0 → ∃ x, a * x = 1 := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
    refine ⟨fun e => hxy ?_, fun a ha => h.mul_inv_cancel ha⟩
    rw [← mul_one x, ← mul_one y, e, mul_zero, mul_zero]
  · rintro ⟨h1, h2⟩
    exact ⟨⟨1, 0, h1⟩, mul_comm, fun ha => h2 _ ha⟩

/-- The rational and the real numbers are fields, the integers are not. -/
theorem number_fields : IsField ℚ ∧ IsField ℝ ∧ ¬ IsField ℤ :=
  ⟨Field.toIsField ℚ, Field.toIsField ℝ, Int.not_isField⟩

/-- A field has no divisors of zero: a product is `0` only if a factor is. -/
theorem field_no_zero_divisors {K : Type*} [Field K] (a b : K)
    (h : a * b = 0) : a = 0 ∨ b = 0 :=
  mul_eq_zero.mp h

/-- **Zero divisors.** Modulo `6` the product of `2` and `3` is `0`, and
neither of them is `0`; so `2 x = 0` does not give `x = 0`. -/
theorem zero_divisors_six :
    (2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 := by
  decide

/-- **One step of Euclid's algorithm.** The pair `a, b` and the pair
`b, a - q b` have the same common divisors, so the same greatest one. -/
theorem euclid_step (a b q : ℤ) :
    (∀ d : ℤ, d ∣ a ∧ d ∣ b ↔ d ∣ b ∧ d ∣ a - q * b) ∧
      Int.gcd a b = Int.gcd b (a - q * b) := by
  constructor
  · intro d
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h', dvd_sub h (h'.mul_left q)⟩
    · rintro ⟨h', h⟩
      exact ⟨(dvd_sub_left (h'.mul_left q)).mp h, h'⟩
  · rw [Int.gcd_comm b, Int.gcd_sub_mul_right_left]

/-- **Which classes have an inverse?** The class of `a` modulo `n` has one
exactly when the greatest common divisor of `a` and `n` is `1`. Behind it
stands Bézout's identity: the greatest common divisor is a combination
`s a + t n` with integers `s` and `t`. -/
theorem inverse_iff (n : ℕ) (a : ℤ) :
    ((∃ x : ZMod n, (a : ZMod n) * x = 1) ↔ Int.gcd a n = 1) ∧
      ∃ s t : ℤ, (Int.gcd a n : ℤ) = s * a + t * n := by
  constructor
  · rw [← isUnit_iff_exists_inv, ZMod.isUnit_intCast_iff_isCoprime,
      isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  · refine ⟨Int.gcdA a n, Int.gcdB a n, ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    ring

/-- **`ℤ / n` is a field exactly for a prime `n`.** -/
theorem field_iff_prime (n : ℕ) (hn : 2 ≤ n) :
    IsField (ZMod n) ↔ n.Prime := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  rw [field_axioms, and_iff_right h10]
  constructor
  · intro h
    rw [Nat.prime_def_lt]
    refine ⟨hn, fun m hm ⟨k, hk⟩ => ?_⟩
    by_contra hm1
    have hm0 : m ≠ 0 := by rintro rfl; omega
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · omega
      · exact hk0
    have hkn : k < n := by
      have : 1 < m := by omega
      nlinarith
    have hmz : (m : ZMod n) ≠ 0 := by
      intro e
      rw [ZMod.natCast_eq_zero_iff] at e
      exact absurd (Nat.le_of_dvd (by omega) e) (by omega)
    obtain ⟨x, hx⟩ := h m hmz
    have hkz : (k : ZMod n) = 0 := by
      have e : (m : ZMod n) * k = 0 := by
        rw [← Nat.cast_mul, ← hk, ZMod.natCast_self]
      calc (k : ZMod n) = (m * x) * k := by rw [hx, one_mul]
        _ = x * (m * k) := by ring
        _ = 0 := by rw [e, mul_zero]
    rw [ZMod.natCast_eq_zero_iff] at hkz
    exact absurd (Nat.le_of_dvd hk0 hkz) (by omega)
  · intro hp a ha
    have := Fact.mk hp
    exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩

/-- The worked example: the four steps of Euclid's algorithm for `101` and
`23`, each remainder written as a combination of the two numbers, and the
inverse of `23` modulo `101`, which is `22`. -/
theorem euclid_example :
    ((101 : ℤ) - 4 * 23 = 9 ∧ (23 : ℤ) - 2 * 9 = 5 ∧ (9 : ℤ) - 5 = 4 ∧
      (5 : ℤ) - 4 = 1) ∧
    ((5 : ℤ) = -2 * 101 + 9 * 23 ∧ (4 : ℤ) = 3 * 101 - 13 * 23 ∧
      (1 : ℤ) = -5 * 101 + 22 * 23) ∧
    (23 : ZMod 101) * 22 = 1 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-! ## Rings and fields: polynomials -/

section Polynomials

open Polynomial

variable {K : Type*} [Field K]

/-- **Division with a remainder.** For polynomials over a field, `g ≠ 0`,
there is exactly one pair `q, r` with `f = g q + r` and `r` of smaller degree
than `g`. -/
theorem division_with_remainder (f g : K[X]) (hg : g ≠ 0) :
    ∃! p : K[X] × K[X], f = g * p.1 + p.2 ∧ p.2.degree < g.degree := by
  have h0 := (EuclideanDomain.div_add_mod f g).symm
  have hr0 := degree_mod_lt f hg
  refine ⟨(f / g, f % g), ⟨h0, hr0⟩, ?_⟩
  rintro ⟨q, r⟩ ⟨h, hr⟩
  dsimp only at h hr
  have e : g * (q - f / g) = f % g - r := by linear_combination h0 - h
  have hq : q = f / g := by
    by_contra hne
    have h1 : (f % g - r).degree < g.degree :=
      (degree_sub_le _ _).trans_lt (max_lt hr0 hr)
    rw [← e, degree_mul] at h1
    have h2 : 0 ≤ (q - f / g).degree :=
      zero_le_degree_iff.mpr (sub_ne_zero.mpr hne)
    exact absurd h1 (not_lt.mpr (le_add_of_nonneg_right h2))
  rw [hq, sub_self, mul_zero, eq_comm, sub_eq_zero] at e
  rw [hq, ← e]

/-- The remainder of `f` at the division by `X - c` is the value `f(c)`; so
`c` is a zero of `f` exactly when `X - c` divides `f`. -/
theorem remainder_is_value (f : K[X]) (c : K) :
    f % (X - C c) = C (f.eval c) ∧ (f.eval c = 0 ↔ X - C c ∣ f) :=
  ⟨mod_X_sub_C_eq_C_eval f c, dvd_iff_isRoot.symm⟩

/-- **At most `n` zeros.** A polynomial of degree `n` over a field, not zero,
has at most `n` different zeros. -/
theorem zeros_at_most_degree (f : K[X]) (hf : f ≠ 0) (s : Finset K)
    (hs : ∀ x ∈ s, f.eval x = 0) : s.card ≤ f.natDegree :=
  card_le_degree_of_subset_roots fun x hx =>
    (mem_roots hf).mpr (hs x (by simpa using hx))

end Polynomials

/-- The worked example: `x³ - 2x + 5 = (x - 2)(x² + 2x + 2) + 9`, and `9` is
the value at `2`. -/
theorem division_example (x : ℝ) :
    x ^ 3 - 2 * x + 5 = (x - 2) * (x ^ 2 + 2 * x + 2) + 9 ∧
      (2 : ℝ) ^ 3 - 2 * 2 + 5 = 9 := by
  constructor
  · ring
  · norm_num

/-- **The field matters.** Modulo `8` the equation `x² = 1` has the four
solutions `1, 3, 5, 7`. -/
theorem four_square_roots :
    ∀ x : ZMod 8, x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by
  decide

/-! ## The field of complex numbers -/

section Remainders

open Polynomial

private lemma zero_at_I (f : ℝ[X]) :
    aeval I f = 0 ↔ (X ^ 2 + 1 : ℝ[X]) ∣ f := by
  have hm : (X ^ 2 + 1 : ℝ[X]).Monic := by monicity!
  have hd2 : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hI : aeval I (X ^ 2 + 1 : ℝ[X]) = 0 := by simp
  constructor
  · intro h
    rw [← modByMonic_eq_zero_iff_dvd hm]
    have h2 : aeval I (f %ₘ (X ^ 2 + 1)) = 0 := by
      rw [← modByMonic_add_div f (X ^ 2 + 1), map_add, map_mul, hI, zero_mul,
        add_zero] at h
      exact h
    have hd : (f %ₘ (X ^ 2 + 1)).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f hm (fun e => by
        rw [e, natDegree_one] at hd2; omega)
      omega
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
    rw [hab] at h2 ⊢
    simp [Complex.ext_iff] at h2
    simp [h2]
  · rintro ⟨g, rfl⟩
    rw [map_mul, hI, zero_mul]

/-- **Complex numbers as remainders.** Real polynomials modulo `X² + 1` are
the complex numbers: the class of `f` corresponds to the number `f(i)`. -/
theorem complex_as_remainders :
    ∃ e : (ℝ[X] ⧸ Ideal.span {(X ^ 2 + 1 : ℝ[X])}) ≃+* ℂ,
      ∀ f : ℝ[X], e (Ideal.Quotient.mk _ f) = aeval I f := by
  let φ : ℝ[X] →+* ℂ := (aeval I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom
  have hφ : ∀ f, φ f = aeval I f := fun _ => rfl
  have hk : RingHom.ker φ = Ideal.span {(X ^ 2 + 1 : ℝ[X])} := by
    ext f
    rw [RingHom.mem_ker, hφ, zero_at_I, Ideal.mem_span_singleton]
  have hs : Function.Surjective φ := fun z =>
    ⟨C z.re + C z.im * X, by rw [hφ]; simp [re_add_im]⟩
  exact ⟨(Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective hs), fun f => rfl⟩

end Remainders

/-- **The complex numbers are a field.** The product in coordinates, the
square of the modulus as `z z̄`, and the inverse `z̄ / |z|²` of `z ≠ 0`. -/
theorem complex_field :
    (∀ x y u v : ℝ, (x + y * I) * (u + v * I) =
      ((x * u - y * v : ℝ) : ℂ) + ((x * v + y * u : ℝ) : ℂ) * I) ∧
      (∀ x y : ℝ, (x + y * I) * conj (x + y * I : ℂ) =
        ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) ∧
      ∀ z : ℂ, z ≠ 0 → z * (conj z / (‖z‖ : ℂ) ^ 2) = 1 := by
  refine ⟨fun x y u v => ?_, fun x y => ?_, fun z hz => ?_⟩
  · push_cast
    linear_combination (y * v : ℂ) * I_sq
  · simp only [map_add, map_mul, conj_ofReal, conj_I]
    push_cast
    linear_combination (-(y : ℂ) ^ 2) * I_sq
  · have h : (‖z‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
    rw [← mul_div_assoc, mul_conj, normSq_eq_norm_sq, ofReal_pow, div_self h]

/-- **Polar form.** Every complex number is its modulus times a number
`cos φ + i sin φ`, which is `e^{iφ}`; at a product the moduli are multiplied
and the angles are added. -/
theorem polar_form :
    (∀ φ : ℝ, exp (φ * I) = cos φ + sin φ * I) ∧
      (∀ z : ℂ, ∃ φ : ℝ, z = ‖z‖ * exp (φ * I)) ∧
      ∀ r s α β : ℝ, (r * exp (α * I)) * (s * exp (β * I)) =
        ((r * s : ℝ) : ℂ) * exp ((α + β) * I) := by
  refine ⟨fun φ => exp_mul_I φ,
    fun z => ⟨arg z, (norm_mul_exp_arg_mul_I z).symm⟩, fun r s α β => ?_⟩
  rw [add_mul, exp_add]
  push_cast
  ring

/-- **De Moivre's formula.** -/
theorem de_moivre (n : ℕ) (φ : ℝ) :
    (cos φ + sin φ * I : ℂ) ^ n = cos (n * φ) + sin (n * φ) * I :=
  cos_add_sin_mul_I_pow n φ

/-- The worked example: `1 + i` has the modulus `√2` and the angle `π / 4`,
and `(1 + i)¹⁰ = 32 i`; also `(1 + i)² = 2 i`. -/
theorem power_example : 1 + I = (Real.sqrt 2 : ℂ) * exp (Real.pi / 4 * I) ∧
    (1 + I) ^ 10 = 32 * I ∧ (1 + I) ^ 2 = 2 * I := by
  have h : (1 + I) ^ 2 = 2 * I := by linear_combination I_sq
  refine ⟨?_, ?_, h⟩
  · have e : (Real.pi / 4 * I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    linear_combination (-(1 + I) / 2) * h2
  · calc (1 + I) ^ 10 = ((1 + I) ^ 2) ^ 5 := by ring
      _ = 32 * I * (I ^ 2) ^ 2 := by rw [h]; ring
      _ = 32 * I := by rw [I_sq]; ring

/-! ## The roots of unity -/

/-- **The roots of unity.** Let `n ≥ 1` and `ω = e^{2πi/n}`. The solutions of
`zⁿ = 1` are the numbers `1, ω, …, ω^(n-1)`, and these are `n` different
numbers. -/
theorem roots_of_unity (n : ℕ) (hn : 0 < n) (w : ℂ)
    (hw : w = exp (2 * Real.pi * I / n)) :
    (∀ z : ℂ, z ^ n = 1 ↔ ∃ k < n, z = w ^ k) ∧
      ∀ k < n, ∀ l < n, w ^ k = w ^ l → k = l := by
  have hp : IsPrimitiveRoot w n := hw ▸ isPrimitiveRoot_exp n hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, fun k hk l hl h =>
    hp.pow_inj hk hl h⟩
  · obtain ⟨k, hk, h⟩ := hp.eq_pow_of_pow_eq_one hz
    exact ⟨k, hk, h.symm⟩
  · rintro ⟨k, -, rfl⟩
    rw [← pow_mul, mul_comm k n, pow_mul, hp.pow_eq_one, one_pow]

/-- **They are a copy of `ℤ / n`.** The map `[k] ↦ ω ^ k` is well defined on
the residues modulo `n`, turns sums into products, is one-to-one, and its
image is the set of all solutions of `zⁿ = 1`. -/
theorem roots_group (n : ℕ) (hn : 0 < n) : ∃ f : ZMod n → ℂ,
    (∀ k : ℤ, f k = exp (2 * Real.pi * I / n) ^ k) ∧
      (∀ a b, f (a + b) = f a * f b) ∧ Function.Injective f ∧
      Set.range f = {z | z ^ n = 1} := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : ∀ k : ℤ, (ZMod.stdAddChar (k : ZMod n) : ℂ) =
      exp (2 * Real.pi * I / n) ^ k := by
    intro k
    rw [ZMod.stdAddChar_coe, ← exp_intCast_mul]
    congr 1
    ring
  refine ⟨fun k => ZMod.stdAddChar k, h1,
    fun a b => AddChar.map_add_eq_mul _ a b, ZMod.injective_stdAddChar, ?_⟩
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    change (ZMod.stdAddChar a : ℂ) ^ n = 1
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  · intro hz
    obtain ⟨k, -, h⟩ := ((roots_of_unity n hn _ rfl).1 z).mp hz
    refine ⟨((k : ℤ) : ZMod n), ?_⟩
    change (ZMod.stdAddChar ((k : ℤ) : ZMod n) : ℂ) = z
    rw [h1, h, zpow_natCast]

/-- **Their sum is zero**, by the trick `w S = S`: in every field, if
`wⁿ = 1` and `w ≠ 1`, then `1 + w + … + w^(n-1) = 0`. -/
theorem sum_of_powers {K : Type*} [Field K] (n : ℕ) (w : K) (h : w ^ n = 1)
    (h1 : w ≠ 1) : ∑ k ∈ Finset.range n, w ^ k = 0 := by
  have hS : w * ∑ k ∈ Finset.range n, w ^ k =
      ∑ k ∈ Finset.range n, w ^ k := by
    have e1 := Finset.sum_range_succ (fun k => w ^ k) n
    have e2 := Finset.sum_range_succ' (fun k => w ^ k) n
    rw [e1, h, pow_zero] at e2
    have e3 := add_right_cancel e2
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun k _ => (pow_succ' w k).symm).trans e3.symm
  have h2 : (w - 1) * ∑ k ∈ Finset.range n, w ^ k = 0 := by
    rw [sub_mul, one_mul, hS, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)

/-- The sum of all `n`-th roots of unity is zero for `n ≥ 2`. -/
theorem roots_sum_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, exp (2 * Real.pi * I / n) ^ k = 0 :=
  sum_of_powers n _ (isPrimitiveRoot_exp n (by omega)).pow_eq_one
    ((isPrimitiveRoot_exp n (by omega)).ne_one (by omega))

/-- **Without a field the sum need not vanish.** Modulo `8` the number `3` is
a square root of `1`, `3 ≠ 1`, and yet `1 + 3 ≠ 0`: there `3 - 1 = 2` is a
divisor of zero. -/
theorem sum_fails_mod_eight :
    (3 : ZMod 8) ^ 2 = 1 ∧ (3 : ZMod 8) ≠ 1 ∧ (1 : ZMod 8) + 3 ≠ 0 ∧
      ((3 : ZMod 8) - 1) * (1 + 3) = 0 := by
  decide

/-- The regular pentagon: `2 cos 72° = (√5 - 1) / 2 = 0.6180…`,
`2 cos 144° = -(√5 + 1) / 2 = -1.6180…`, and with `1` they add up to `0`. -/
theorem pentagon_sum :
    2 * Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 2 ∧
      2 * Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 2 ∧
      1 + 2 * Real.cos (2 * Real.pi / 5) + 2 * Real.cos (4 * Real.pi / 5) =
        0 ∧ |2 * Real.cos (2 * Real.pi / 5) - 0.6180| < 0.00005 ∧
      |2 * Real.cos (4 * Real.pi / 5) + 1.6180| < 0.00005 := by
  have h1 : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [← Real.cos_pi_sub]; congr 1; ring
  have h2 : Real.cos (2 * Real.pi / 5) =
      2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have a1 : 2 * Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 2 := by
    rw [h2, Real.cos_pi_div_five]
    linear_combination h5 / 4
  have a2 : 2 * Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 2 := by
    rw [h1, Real.cos_pi_div_five]
    ring
  have b1 : 2.23606 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b2 : Real.sqrt 5 < 2.23607 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨a1, a2, by rw [a1, a2]; ring, ?_, ?_⟩
  · rw [a1, abs_lt]; constructor <;> linarith
  · rw [a2, abs_lt]; constructor <;> linarith

/-! ## The answers of the exercises -/

/-- `[a] ↦ [a]` is well defined from the residues modulo `6` to those modulo
`3`, but not to those modulo `4`. -/
theorem exercise_residue_maps :
    (∃ f : ZMod 6 → ZMod 3, ∀ a : ℤ, f a = a) ∧
      ¬ ∃ f : ZMod 6 → ZMod 4, ∀ a : ℤ, f a = a := by
  constructor
  · refine ⟨ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3), fun a => ?_⟩
    exact map_intCast _ a
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have h6 := hf 6
    have e : ((6 : ℤ) : ZMod 6) = ((0 : ℤ) : ZMod 6) := by decide
    rw [e, h0] at h6
    exact absurd h6 (by decide)

/-- The word `abbabab` is `bab`, the mirror in the vertical axis. -/
theorem exercise_word :
    mirrorA * mirrorB * mirrorB * mirrorA * mirrorB * mirrorA * mirrorB =
      mirrorB * mirrorA * mirrorB ∧
      ∀ x y : ℝ, (mirrorB * mirrorA * mirrorB) ⟨x, y⟩ = ⟨-x, y⟩ := by
  refine ⟨?_, fun x y => (square_words x y).2.2.1.2⟩
  rw [mul_assoc mirrorA mirrorB mirrorB, square_relations.2.1, mul_one,
    square_relations.1, one_mul]

/-- The map `k ↦ i ^ k` from the integers: a homomorphism whose kernel
consists of the multiples of `4` and whose image is `{1, i, -1, -i}`. -/
theorem exercise_powers_of_i :
    (∀ k l : ℤ, I ^ (k + l) = I ^ k * I ^ l) ∧
      (∀ k : ℤ, I ^ k = 1 ↔ (4 : ℤ) ∣ k) ∧
      {z | ∃ k : ℤ, I ^ k = z} = {1, I, -1, -I} := by
  have hI : IsPrimitiveRoot I 4 := isPrimitiveRoot_I
  refine ⟨fun k l => zpow_add₀ I_ne_zero k l,
    fun k => by exact_mod_cast hI.zpow_eq_one_iff_dvd k, ?_⟩
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    have e : I ^ k = I ^ (k % 4) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 4]
      rw [zpow_add₀ I_ne_zero, zpow_mul]
      norm_cast
      rw [I_pow_four, one_zpow, mul_one]
    rw [e]
    have h0 := Int.emod_nonneg k (show (4 : ℤ) ≠ 0 by norm_num)
    have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 4 by norm_num)
    generalize k % 4 = m at h0 h1
    interval_cases m
    · simp
    · simp
    · right; right; left; exact_mod_cast I_sq
    · right; right; right; exact_mod_cast I_pow_three
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
    · exact ⟨2, by exact_mod_cast I_sq⟩
    · exact ⟨3, by exact_mod_cast I_pow_three⟩

open Matrix in
/-- The tetrahedron with the corners `(1, 1, 1)`, `(1, -1, -1)`,
`(-1, 1, -1)`, `(-1, -1, 1)`: of the 24 rotations of the cube 12 carry it
onto itself; they carry a corner to 4 places, and 3 of them keep it. -/
theorem exercise_tetrahedron (T : Finset (Fin 3 → ℤ))
    (hT : T = {![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]}) :
    (cube.filter fun M => T.image (M *ᵥ ·) = T).card = 12 ∧
      ((cube.filter fun M => T.image (M *ᵥ ·) = T).image
        fun M => M *ᵥ ![1, 1, 1]).card = 4 ∧
      ((cube.filter fun M => T.image (M *ᵥ ·) = T).filter
        fun M => M *ᵥ ![1, 1, 1] = ![1, 1, 1]).card = 3 := by
  subst hT
  decide +kernel

/-- Modulo `31` the inverse of `7` is `9`, and `7 x = 5` has the one solution
`x = 14`. -/
theorem exercise_congruence : (7 : ZMod 31) * 9 = 1 ∧
    ∀ x : ZMod 31, 7 * x = 5 ↔ x = 14 := by
  decide

/-- The solutions of `z³ = 8 i` are `√3 + i`, `-√3 + i` and `-2 i`, and their
sum is `0`. -/
theorem exercise_cube_roots :
    (∀ z : ℂ, z ^ 3 = 8 * I ↔ z = Real.sqrt 3 + I ∨ z = -Real.sqrt 3 + I ∨
      z = -2 * I) ∧
      (Real.sqrt 3 + I : ℂ) + (-Real.sqrt 3 + I) + -2 * I = 0 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have key : ∀ z : ℂ, z ^ 3 - 8 * I = (z - (Real.sqrt 3 + I)) *
      ((z - (-Real.sqrt 3 + I)) * (z - -2 * I)) := by
    intro z
    linear_combination (z + 2 * I) * h3 + (3 * z - 2 * I) * I_sq
  refine ⟨fun z => ?_, by ring⟩
  rw [← sub_eq_zero, key, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero]

end IntroGroups
