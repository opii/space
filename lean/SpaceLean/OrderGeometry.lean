import Mathlib

/-!
# Order geometry: betweenness, Pasch's axiom, the Sylvester–Gallai theorem

The first chapter of Z. Lučić, *Euklidska i hiperbolička geometrija*, checked from the axioms: a
plane of order geometry is a set of points with its lines and the relation "between" (`Plane`:
I1–I3, three points that are not on one line, II1–II6), without distances, angles or coordinates.

* Consequences of the axioms (§2–4 of the book): of three points of a line exactly one is between
  the other two, no line meets all three sides of a triangle, every segment has infinitely many
  points, a point splits a line and a line splits the plane into two sides, and the theorem of
  Sylvester and Gallai by Coxeter's proof, which uses the order alone.
* Models: the Cartesian plane, and by the gnomonic projection the open hemisphere, whose lines are
  great circles. Not models: a circle, the lattice of whole numbers (everything but Pasch's axiom
  holds), and the nine inflection points of a complex cubic, where no line has exactly two points.
* In coordinates: the parity of the number of sides that a ray meets (§6), the sign rules, the
  chains of triangles and the two orientations (§9), the counts of regions, and the five regular
  polyhedra (§8).

Used by the lesson `ehg_order_topology.html`.
-/

open Set

namespace Pasch

/-- A plane of order geometry: a set of points with distinguished subsets, the lines, and a relation
"`B` is between `A` and `C`", under the axioms I1–I3, the existence of three points that are not on
one line, and II1–II6 of Lučić, §1–2. -/
structure Plane (P : Type*) where
  lines : Set (Set P)
  btw : P → P → P → Prop
  I1 : ∀ p ∈ lines, ∃ A ∈ p, ∃ B ∈ p, A ≠ B
  I2 : ∀ A B, A ≠ B → ∃ p ∈ lines, A ∈ p ∧ B ∈ p
  I3 : ∀ p ∈ lines, ∀ q ∈ lines, ∀ A B, A ≠ B → A ∈ p → B ∈ p → A ∈ q → B ∈ q → p = q
  I4 : ∃ A B C, A ≠ B ∧ ∀ p ∈ lines, ¬(A ∈ p ∧ B ∈ p ∧ C ∈ p)
  II1 : ∀ A B C, btw A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ∃ p ∈ lines, A ∈ p ∧ B ∈ p ∧ C ∈ p
  II2 : ∀ A B C, btw A B C → btw C B A
  II3 : ∀ A B C, btw A B C → ¬btw A C B
  II4 : ∀ A B, A ≠ B → ∃ C, btw A B C
  II5 : ∀ p ∈ lines, ∀ A ∈ p, ∀ B ∈ p, ∀ C ∈ p, A ≠ B → B ≠ C → A ≠ C →
    btw A B C ∨ btw B C A ∨ btw C A B
  II6 : ∀ A B C, (∀ p ∈ lines, ¬(A ∈ p ∧ B ∈ p ∧ C ∈ p)) → ∀ p ∈ lines, A ∉ p → B ∉ p → C ∉ p →
    ∀ R ∈ p, btw A R B → (∃ Q ∈ p, btw A Q C) ∨ ∃ Q ∈ p, btw B Q C

namespace Plane

variable {P : Type*} (G : Plane P)

/-- Three points that are not on one line. -/
def Free (A B C : P) : Prop := ∀ p ∈ G.lines, ¬(A ∈ p ∧ B ∈ p ∧ C ∈ p)

variable {G}

/-! ## 1. Incidence -/

/-- Two different lines have at most one common point. -/
theorem meet_unique {p q : Set P} (hp : p ∈ G.lines) (hq : q ∈ G.lines) (hpq : p ≠ q) {X Y : P}
    (h1 : X ∈ p) (h2 : X ∈ q) (h3 : Y ∈ p) (h4 : Y ∈ q) : X = Y := by
  by_contra h
  exact hpq (G.I3 p hp q hq X Y h h1 h3 h2 h4)

theorem Free.rot {A B C : P} (h : G.Free A B C) : G.Free B C A :=
  fun p hp hh => h p hp ⟨hh.2.2, hh.1, hh.2.1⟩

theorem Free.swap {A B C : P} (h : G.Free A B C) : G.Free B A C :=
  fun p hp hh => h p hp ⟨hh.2.1, hh.1, hh.2.2⟩

/-- Every point is on some line. -/
theorem exists_line (A : P) : ∃ p ∈ G.lines, A ∈ p := by
  obtain ⟨X, Y, Z, hXY, -⟩ := G.I4
  by_cases h : A = X
  · subst h
    obtain ⟨p, hp, h1, -⟩ := G.I2 A Y hXY
    exact ⟨p, hp, h1⟩
  · obtain ⟨p, hp, h1, -⟩ := G.I2 A X h
    exact ⟨p, hp, h1⟩

theorem Free.ne {A B C : P} (h : G.Free A B C) : A ≠ B := by
  rintro rfl
  by_cases hAC : A = C
  · subst hAC
    obtain ⟨p, hp, h1⟩ := exists_line (G := G) A
    exact h p hp ⟨h1, h1, h1⟩
  · obtain ⟨p, hp, h1, h2⟩ := G.I2 A C hAC
    exact h p hp ⟨h1, h1, h2⟩

theorem Free.ne' {A B C : P} (h : G.Free A B C) : B ≠ C := h.rot.ne

theorem Free.ne'' {A B C : P} (h : G.Free A B C) : A ≠ C := h.rot.rot.ne.symm

/-- Outside every line there is a point. -/
theorem exists_off {p : Set P} (hp : p ∈ G.lines) : ∃ E, E ∉ p := by
  obtain ⟨X, Y, Z, -, h⟩ := G.I4
  by_contra hcon
  push Not at hcon
  exact h p hp ⟨hcon X, hcon Y, hcon Z⟩

theorem free_of_off {p : Set P} (hp : p ∈ G.lines) {A B C : P} (hAB : A ≠ B) (hA : A ∈ p)
    (hB : B ∈ p) (hC : C ∉ p) : G.Free A B C := by
  intro q hq h
  rw [G.I3 q hq p hp A B hAB h.1 h.2.1 hA hB] at h
  exact hC h.2.2

/-! ## 2. Order on a line and Pasch's axiom -/

/-- If `B` is between `A` and `C`, a line through two of the three points contains the third. -/
theorem mem_mid {A B C : P} (h : G.btw A B C) {p : Set P} (hp : p ∈ G.lines) (hA : A ∈ p)
    (hC : C ∈ p) : B ∈ p := by
  obtain ⟨-, -, hAC, q, hq, h1, h2, h3⟩ := G.II1 A B C h
  rwa [G.I3 p hp q hq A C hAC hA hC h1 h3]

theorem mem_end {A B C : P} (h : G.btw A B C) {p : Set P} (hp : p ∈ G.lines) (hA : A ∈ p)
    (hB : B ∈ p) : C ∈ p := by
  obtain ⟨hAB, -, -, q, hq, h1, h2, h3⟩ := G.II1 A B C h
  rwa [G.I3 p hp q hq A B hAB hA hB h1 h2]

theorem mem_start {A B C : P} (h : G.btw A B C) {p : Set P} (hp : p ∈ G.lines) (hB : B ∈ p)
    (hC : C ∈ p) : A ∈ p := mem_end (G.II2 A B C h) hp hC hB

/-- **Theorem 2.1.** Of three points of a line at most one is between the other two; with II5,
exactly one. -/
theorem only_one {A B C : P} (h : G.btw A B C) : ¬G.btw B C A ∧ ¬G.btw C A B :=
  ⟨fun h1 => G.II3 A B C h (G.II2 B C A h1), fun h1 => G.II3 C B A (G.II2 A B C h) h1⟩

theorem three_sides_aux {A B C P' Q R : P} (h : G.Free A B C) (hR : G.btw A R B)
    (hP : G.btw B P' C) (hQ : G.btw C Q A) (hm : G.btw P' Q R) : False := by
  obtain ⟨l, hl, lA, lC⟩ := G.I2 A C h.ne''
  have lQ : Q ∈ l := mem_mid hQ hl lC lA
  have lB : B ∉ l := fun hB => h l hl ⟨lA, hB, lC⟩
  have lP : P' ∉ l := fun h1 => lB (mem_start hP hl h1 lC)
  have lR : R ∉ l := fun h1 => lB (mem_end hR hl lA h1)
  have hfree : G.Free P' R B := by
    intro m hm' h1
    have hC : C ∈ m := mem_end hP hm' h1.2.2 h1.1
    have hA : A ∈ m := mem_start hR hm' h1.2.1 h1.2.2
    exact h m hm' ⟨hA, h1.2.2, hC⟩
  obtain ⟨-, -, -, bc, hbc, b1, b2, b3⟩ := G.II1 B P' C hP
  obtain ⟨-, -, -, ab, hab, a1, a2, a3⟩ := G.II1 A R B hR
  rcases G.II6 P' R B hfree l hl lP lR lB Q lQ hm with ⟨X, hX, h1⟩ | ⟨X, hX, h1⟩
  · have hXC : X = C := by
      refine meet_unique hl hbc (fun e => lB (e ▸ b1)) hX (mem_mid h1 hbc b2 b1) lC b3
    rw [hXC] at h1
    exact G.II3 B P' C hP (G.II2 P' C B h1)
  · have hXA : X = A := by
      refine meet_unique hl hab (fun e => lB (e ▸ a3)) hX (mem_mid h1 hab a2 a3) lA a1
    rw [hXA] at h1
    exact G.II3 B R A (G.II2 A R B hR) (G.II2 R A B h1)

/-- **Theorem 2.3.** No line meets all three open sides of a triangle. -/
theorem not_three_sides {A B C : P} (h : G.Free A B C) {p : Set P} (hp : p ∈ G.lines) {P' Q R : P}
    (pR : R ∈ p) (pP : P' ∈ p) (pQ : Q ∈ p) (hR : G.btw A R B) (hP : G.btw B P' C)
    (hQ : G.btw C Q A) : False := by
  obtain ⟨-, r2, -, ab, hab, a1, a2, a3⟩ := G.II1 A R B hR
  obtain ⟨-, r3, -, bc, hbc, b1, b2, b3⟩ := G.II1 B P' C hP
  obtain ⟨-, r4, -, ca, hca, c1, c2, c3⟩ := G.II1 C Q A hQ
  have n1 : ab ≠ bc := fun e => h ab hab ⟨a1, a3, e ▸ b3⟩
  have n2 : bc ≠ ca := fun e => h bc hbc ⟨e ▸ c3, b1, b3⟩
  have n3 : ca ≠ ab := fun e => h ca hca ⟨c3, e ▸ a3, c1⟩
  have hPQ : P' ≠ Q := fun e => r3 (meet_unique hbc hca n2 b2 (e ▸ c2) b3 c1)
  have hQR : Q ≠ R := fun e => r4 (meet_unique hca hab n3 c2 (e ▸ a2) c3 a1)
  have hPR : P' ≠ R := fun e => r2 (meet_unique hab hbc n1 a2 (e ▸ b2) a3 b1)
  rcases G.II5 p hp P' pP Q pQ R pR hPQ hQR hPR with h1 | h1 | h1
  · exact three_sides_aux h hR hP hQ h1
  · -- `R` is between `Q` and `P'`
    exact three_sides_aux (A := A) (B := C) (C := B) (R := Q) (P' := P') (Q := R)
      (fun q hq hh => h q hq ⟨hh.1, hh.2.2, hh.2.1⟩) (G.II2 _ _ _ hQ) (G.II2 _ _ _ hP)
      (G.II2 _ _ _ hR) (G.II2 _ _ _ h1)
  · -- `P'` is between `R` and `Q`
    exact three_sides_aux (A := B) (B := A) (C := C) (R := R) (P' := Q) (Q := P')
      h.swap (G.II2 _ _ _ hR) (G.II2 _ _ _ hQ) (G.II2 _ _ _ hP) (G.II2 _ _ _ h1)

/-- **Theorem 2.4.** Between any two points there is a point: this needs Pasch's axiom. -/
theorem exists_between {A B : P} (hAB : A ≠ B) : ∃ C, G.btw A C B := by
  obtain ⟨l, hl, lA, lB⟩ := G.I2 A B hAB
  obtain ⟨P', hP⟩ := exists_off hl
  have hBP : B ≠ P' := fun e => hP (e ▸ lB)
  obtain ⟨Q, hQ⟩ := G.II4 B P' hBP
  have lQ : Q ∉ l := fun h => hP (mem_mid hQ hl lB h)
  have hAQ : A ≠ Q := fun e => lQ (e ▸ lA)
  obtain ⟨R, hR⟩ := G.II4 A Q hAQ
  obtain ⟨-, hPQ, hBQ, bq, hbq, b1, b2, b3⟩ := G.II1 B P' Q hQ
  obtain ⟨-, hQR, hAR, aq, haq, a1, a2, a3⟩ := G.II1 A Q R hR
  have hne : bq ≠ aq := fun e => lQ (by
    rw [G.I3 l hl bq hbq A B hAB lA lB (e ▸ a1) b1]
    exact b3)
  have hRP : R ≠ P' := fun e => hPQ (meet_unique hbq haq hne b2 (e ▸ a3) b3 a2)
  obtain ⟨m, hm, mR, mP⟩ := G.I2 R P' hRP
  have mQ : Q ∉ m := by
    intro h
    have e1 := G.I3 m hm bq hbq P' Q hPQ mP h b2 b3
    have e2 := G.I3 m hm aq haq Q R hQR h mR a2 a3
    exact hne (e1.symm.trans e2)
  have mB : B ∉ m := fun h => mQ (mem_end hQ hm h mP)
  have mA : A ∉ m := fun h => mQ (mem_mid hR hm h mR)
  have hfree : G.Free B Q A := fun q hq h => lQ (by
    rw [G.I3 l hl q hq A B hAB lA lB h.2.2 h.1]
    exact h.2.1)
  rcases G.II6 B Q A hfree m hm mB mQ mA P' mP hQ with ⟨X, hX, h1⟩ | ⟨X, hX, h1⟩
  · exact ⟨X, G.II2 _ _ _ h1⟩
  · have hXR : X = R := meet_unique hm haq (fun e => mQ (e ▸ a2)) hX (mem_mid h1 haq a2 a1) mR a3
    rw [hXR] at h1
    exact absurd (G.II2 _ _ _ h1) (G.II3 _ _ _ hR)

/-! ## 3. A line has two sides -/

variable (G) in
/-- The line `p` separates the points `X` and `Y`: it meets the open segment `XY`. -/
def Opp (p : Set P) (X Y : P) : Prop := ∃ R ∈ p, G.btw X R Y

theorem Opp.symm {p : Set P} {X Y : P} (h : G.Opp p X Y) : G.Opp p Y X := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR, G.II2 _ _ _ h⟩

theorem not_opp_self {p : Set P} {X : P} : ¬G.Opp p X X := by
  rintro ⟨R, -, h⟩
  exact (G.II1 _ _ _ h).2.2.1 rfl

theorem opp_free {p : Set P} (hp : p ∈ G.lines) {X Y Z : P} (hX : X ∉ p) (hY : Y ∉ p) (hZ : Z ∉ p)
    (hf : G.Free X Y Z) (h : G.Opp p X Z) : G.Opp p X Y ∨ G.Opp p Y Z := by
  obtain ⟨R, hR, h⟩ := h
  rcases G.II6 X Z Y (fun q hq hh => hf q hq ⟨hh.1, hh.2.2, hh.2.1⟩) p hp hX hZ hY R hR h
    with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Opp.symm h1)

theorem not_opp_free {p : Set P} (hp : p ∈ G.lines) {X Y Z : P} (hf : G.Free X Y Z)
    (h1 : G.Opp p X Y) (h2 : G.Opp p Y Z) (h3 : G.Opp p X Z) : False := by
  obtain ⟨R, hR, h1⟩ := h1
  obtain ⟨P', hP, h2⟩ := h2
  obtain ⟨Q, hQ, h3⟩ := h3
  exact not_three_sides hf hp hR hP hQ h1 h2 (G.II2 _ _ _ h3)

/-- A helper: a point off the line `q`, on the same side of `p` as the point `Y` of `q`. -/
theorem exists_helper {p q : Set P} (hp : p ∈ G.lines) (hq : q ∈ G.lines) {Y : P} (hY : Y ∉ p)
    (hYq : Y ∈ q) : ∃ W, W ∉ p ∧ W ∉ q ∧ ¬G.Opp p Y W := by
  have hpq : p ≠ q := fun e => hY (e ▸ hYq)
  obtain ⟨T, hTp, hTq⟩ : ∃ T ∈ p, T ∉ q := by
    obtain ⟨A, hA, B, hB, hAB⟩ := G.I1 p hp
    by_contra hcon
    push Not at hcon
    exact hAB (meet_unique hp hq hpq hA (hcon A hA) hB (hcon B hB))
  have hTY : T ≠ Y := fun e => hY (e ▸ hTp)
  obtain ⟨W, hW⟩ := G.II4 T Y hTY
  have hWp : W ∉ p := fun h => hY (mem_mid hW hp hTp h)
  refine ⟨W, hWp, fun h => hTq (mem_start hW hq hYq h), ?_⟩
  rintro ⟨R, hR, h⟩
  obtain ⟨-, -, -, m, hm, m1, m2, m3⟩ := G.II1 _ _ _ hW
  have : R = T := meet_unique hp hm (fun e => hY (e ▸ m2)) hR (mem_mid h hm m2 m3) hTp m1
  rw [this] at h
  exact (only_one hW).2 (G.II2 _ _ _ h)

/-- **The sides of a line, I.** If `X` and `Z` are on different sides of `p`, every other point is
on a different side than one of them. -/
theorem opp_split {p : Set P} (hp : p ∈ G.lines) {X Y Z : P} (hX : X ∉ p) (hY : Y ∉ p)
    (hZ : Z ∉ p) (h : G.Opp p X Z) : G.Opp p X Y ∨ G.Opp p Y Z := by
  by_cases hf : G.Free X Y Z
  · exact opp_free hp hX hY hZ hf h
  · unfold Free at hf
    push Not at hf
    obtain ⟨q, hq, qX, qY, qZ⟩ := hf
    by_cases hXY : X = Y
    · subst hXY
      exact Or.inr h
    by_cases hYZ : Y = Z
    · subst hYZ
      exact Or.inl h
    have hXZ : X ≠ Z := by
      rintro rfl
      exact not_opp_self h
    obtain ⟨W, hWp, hWq, hYW⟩ := exists_helper hp hq hY qY
    have f1 : G.Free X W Z := fun m hm hh => hWq (by
      rw [G.I3 q hq m hm X Z hXZ qX qZ hh.1 hh.2.2]
      exact hh.2.1)
    have f2 : G.Free X Y W := free_of_off hq hXY qX qY hWq
    have f3 : G.Free Y Z W := free_of_off hq hYZ qY qZ hWq
    rcases opp_free hp hX hWp hZ f1 h with h1 | h1
    · rcases opp_free hp hX hY hWp f2 h1 with h2 | h2
      · exact Or.inl h2
      · exact absurd h2 hYW
    · rcases opp_free hp hWp hY hZ (fun m hm hh => f3 m hm ⟨hh.2.1, hh.2.2, hh.1⟩) h1 with h2 | h2
      · exact absurd h2.symm hYW
      · exact Or.inr h2

/-- **The sides of a line, II.** Of three points off `p` two are on the same side. -/
theorem not_opp_three {p : Set P} (hp : p ∈ G.lines) {X Y Z : P} (hX : X ∉ p) (hY : Y ∉ p)
    (hZ : Z ∉ p) (h1 : G.Opp p X Y) (h2 : G.Opp p Y Z) (h3 : G.Opp p X Z) : False := by
  by_cases hf : G.Free X Y Z
  · exact not_opp_free hp hf h1 h2 h3
  · unfold Free at hf
    push Not at hf
    obtain ⟨q, hq, qX, qY, qZ⟩ := hf
    have hXY : X ≠ Y := by
      rintro rfl
      exact not_opp_self h1
    have hYZ : Y ≠ Z := by
      rintro rfl
      exact not_opp_self h2
    have hXZ : X ≠ Z := by
      rintro rfl
      exact not_opp_self h3
    obtain ⟨W, hWp, hWq, hYW⟩ := exists_helper hp hq hY qY
    have a1 : G.Opp p X W := by
      rcases opp_split hp hX hWp hY h1 with h | h
      · exact h
      · exact absurd h.symm hYW
    have a2 : G.Opp p W Z := by
      rcases opp_split hp hY hWp hZ h2 with h | h
      · exact absurd h hYW
      · exact h
    have f1 : G.Free X W Z := fun m hm hh => hWq (by
      rw [G.I3 q hq m hm X Z hXZ qX qZ hh.1 hh.2.2]
      exact hh.2.1)
    exact not_opp_free hp f1 a1 a2 h3

/-- **Theorem 4.1.** Every line has exactly two sides: there are points on different sides, and
every point off the line is on the side of exactly one of them. -/
theorem two_sides {p : Set P} (hp : p ∈ G.lines) :
    ∃ X Z, X ∉ p ∧ Z ∉ p ∧ G.Opp p X Z ∧
      ∀ Y, Y ∉ p → (¬G.Opp p X Y ∧ G.Opp p Y Z) ∨ (G.Opp p X Y ∧ ¬G.Opp p Y Z) := by
  obtain ⟨X, hX⟩ := exists_off hp
  obtain ⟨T, hT, -⟩ := G.I1 p hp
  obtain ⟨Z, hZ⟩ := G.II4 X T fun e => hX (e ▸ hT)
  have hZp : Z ∉ p := fun h => hX (mem_start hZ hp hT h)
  have hXZ : G.Opp p X Z := ⟨T, hT, hZ⟩
  refine ⟨X, Z, hX, hZp, hXZ, fun Y hY => ?_⟩
  by_cases h1 : G.Opp p X Y
  · exact Or.inr ⟨h1, fun h2 => not_opp_three hp hX hY hZp h1 h2 hXZ⟩
  · rcases opp_split hp hX hY hZp hXZ with h2 | h2
    · exact absurd h2 h1
    · exact Or.inl ⟨h1, h2⟩

/-- **Four points on a line.** -/
theorem trans {A B C D : P} (h1 : G.btw A B C) (h2 : G.btw A C D) :
    G.btw B C D ∧ G.btw A B D := by
  obtain ⟨nAC, nCD, nAD, q, hq, qA, qC, qD⟩ := G.II1 _ _ _ h2
  have qB : B ∈ q := mem_mid h1 hq qA qC
  obtain ⟨nAB, nBC, -, -⟩ := G.II1 _ _ _ h1
  obtain ⟨E, hE⟩ := exists_off hq
  -- a line through `C`
  have step : ∀ {X Y Z : P}, X ∈ q → Y ∈ q → Z ∈ q → ∀ {T : P}, T ∈ q → X ≠ T → Y ≠ T → Z ≠ T →
      G.btw X T Z → ¬G.btw X T Y → G.btw Y T Z := by
    intro X Y Z qX qY qZ T qT hX hY hZ hXZ hXY
    obtain ⟨l, hl, lT, lE⟩ := G.I2 T E fun e => hE (e ▸ qT)
    have hlq : l ≠ q := fun e => hE (e ▸ lE)
    have off : ∀ {U : P}, U ∈ q → U ≠ T → U ∉ l := fun qU hU lU =>
      hU (meet_unique hl hq hlq lU qU lT qT)
    rcases opp_split hl (off qX hX) (off qY hY) (off qZ hZ) ⟨T, lT, hXZ⟩
      with ⟨R, hR, h⟩ | ⟨R, hR, h⟩
    · have : R = T := meet_unique hl hq hlq hR (mem_mid h hq qX qY) lT qT
      exact absurd (this ▸ h) hXY
    · have : R = T := meet_unique hl hq hlq hR (mem_mid h hq qY qZ) lT qT
      exact this ▸ h
  have h3 : G.btw B C D := step qA qB qD qC nAC nBC nCD.symm h2 (G.II3 _ _ _ h1)
  refine ⟨h3, ?_⟩
  have h4 : ¬G.btw C B D := fun h => (only_one h3).2 (G.II2 _ _ _ h)
  have nBD : B ≠ D := (G.II1 _ _ _ h3).2.2.1
  have := step qC qD qA qB nBC.symm nBD.symm nAB (G.II2 _ _ _ h1) h4
  exact G.II2 _ _ _ this

/-- **Theorem 2.5.** Every open segment contains infinitely many points, so a plane of order
geometry is never finite. -/
theorem infinite_segment {A B : P} (hAB : A ≠ B) : {X | G.btw A X B}.Infinite := by
  choose f hf using fun X : {X // A ≠ X} => exists_between (G := G) X.2
  let g : ℕ → {X // A ≠ X} := fun n =>
    Nat.rec ⟨B, hAB⟩ (fun _ X => ⟨f X, (G.II1 _ _ _ (hf X)).1⟩) n
  have hstep : ∀ n, G.btw A (g (n + 1)).1 (g n).1 := fun n => hf (g n)
  have : IsTrans P fun X Y => G.btw A Y X :=
    ⟨fun X Y Z h1 h2 => (trans h2 h1).2⟩
  have hlt : ∀ {m n : ℕ}, m < n → G.btw A (g n).1 (g m).1 := fun hmn =>
    Nat.rel_of_forall_rel_succ_of_lt (fun X Y => G.btw A Y X) (f := fun n => (g n).1) hstep hmn
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (g (n + 1)).1) ?_ fun n => ?_
  · intro m n h
    by_contra hne
    simp only at h
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have := hlt (Nat.succ_lt_succ h1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h] at this
      exact (G.II1 _ _ _ this).2.1 rfl
    · have := hlt (Nat.succ_lt_succ h1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h] at this
      exact (G.II1 _ _ _ this).2.1 rfl
  · exact hlt (Nat.succ_pos n)

/-! ## 4. The theorem of Sylvester and Gallai -/

theorem opp_of_btw {p : Set P} {X A Y : P} (hA : A ∈ p) (h : G.btw X A Y) : G.Opp p X Y :=
  ⟨A, hA, h⟩

/-- On the line `k` through the point `A` of `m`, `A` is the only point where `k` can separate. -/
theorem btw_of_opp {m k : Set P} (hm : m ∈ G.lines) (hk : k ∈ G.lines) (hmk : m ≠ k) {A X Y : P}
    (mA : A ∈ m) (kA : A ∈ k) (kX : X ∈ k) (kY : Y ∈ k) (h : G.Opp m X Y) : G.btw X A Y := by
  obtain ⟨R, hR, h⟩ := h
  have : R = A := meet_unique hm hk hmk hR (mem_mid h hk kX kY) mA kA
  exact this ▸ h

theorem pick_aux {m k T : Set P} (hm : m ∈ G.lines) (hk : k ∈ G.lines) (hmk : m ≠ k) {A X Y Z : P}
    (mA : A ∈ m) (kA : A ∈ k) (kX : X ∈ k) (kY : Y ∈ k) (kZ : Z ∈ k) (tX : X ∈ T) (tY : Y ∈ T)
    (tZ : Z ∈ T) (hAX : A ≠ X) (hAY : A ≠ Y) (hAZ : A ≠ Z) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (h : G.btw A X Y) :
    ∃ X' Y' Z', X' ∈ T ∧ Y' ∈ T ∧ Z' ∈ T ∧ X' ∈ k ∧ Y' ∈ k ∧ Z' ∈ k ∧ Z' ≠ Y' ∧ G.btw A X' Y' ∧
      ¬G.btw A Z' Y' := by
  by_cases h1 : G.btw A Z Y
  · have off : ∀ {U : P}, U ∈ k → A ≠ U → U ∉ m := fun kU hU mU =>
      hU (meet_unique hm hk hmk mA kA mU kU)
    rcases G.II5 k hk A kA X kX Z kZ hAX hXZ hAZ with h2 | h2 | h2
    · exact ⟨X, Z, Y, tX, tZ, tY, kX, kZ, kY, hYZ, h2, G.II3 _ _ _ h1⟩
    · exact ⟨Z, X, Y, tZ, tX, tY, kZ, kX, kY, (G.II1 _ _ _ h).2.1.symm, G.II2 _ _ _ h2,
        G.II3 _ _ _ h⟩
    · exfalso
      rcases opp_split hm (off kZ hAZ) (off kY hAY) (off kX hAX) ⟨A, mA, h2⟩ with h3 | h3
      · exact (only_one h1).2 (G.II2 _ _ _ (btw_of_opp hm hk hmk mA kA kZ kY h3))
      · exact (only_one h).2 (btw_of_opp hm hk hmk mA kA kY kX h3)
  · exact ⟨X, Y, Z, tX, tY, tZ, kX, kY, kZ, hYZ.symm, h, h1⟩

/-- Of three points of a line that are different from `A` one can name two, `X` and `Y`, with `X`
between `A` and `Y`, and a third one that is not between `A` and `Y`. -/
theorem pick {m k T : Set P} (hm : m ∈ G.lines) (hk : k ∈ G.lines) (hmk : m ≠ k) {A U V W : P}
    (mA : A ∈ m) (kA : A ∈ k) (kU : U ∈ k) (kV : V ∈ k) (kW : W ∈ k) (tU : U ∈ T) (tV : V ∈ T)
    (tW : W ∈ T) (hAU : A ≠ U) (hAV : A ≠ V) (hAW : A ≠ W) (hUV : U ≠ V) (hUW : U ≠ W)
    (hVW : V ≠ W) :
    ∃ X' Y' Z', X' ∈ T ∧ Y' ∈ T ∧ Z' ∈ T ∧ X' ∈ k ∧ Y' ∈ k ∧ Z' ∈ k ∧ Z' ≠ Y' ∧ G.btw A X' Y' ∧
      ¬G.btw A Z' Y' := by
  have off : ∀ {U : P}, U ∈ k → A ≠ U → U ∉ m := fun kU hU mU =>
    hU (meet_unique hm hk hmk mA kA mU kU)
  -- two of the three points are on the same side of `A`
  have pair : ∀ {X Y Z : P}, X ∈ k → Y ∈ k → Z ∈ k → X ∈ T → Y ∈ T → Z ∈ T → A ≠ X → A ≠ Y →
      A ≠ Z → X ≠ Y → X ≠ Z → Y ≠ Z → ¬G.btw X A Y →
      ∃ X' Y' Z', X' ∈ T ∧ Y' ∈ T ∧ Z' ∈ T ∧ X' ∈ k ∧ Y' ∈ k ∧ Z' ∈ k ∧ Z' ≠ Y' ∧
        G.btw A X' Y' ∧ ¬G.btw A Z' Y' := by
    intro X Y Z kX kY kZ tX tY tZ aX aY aZ nXY nXZ nYZ h
    rcases G.II5 k hk A kA X kX Y kY aX nXY aY with h1 | h1 | h1
    · exact pick_aux hm hk hmk mA kA kX kY kZ tX tY tZ aX aY aZ nXZ nYZ h1
    · exact pick_aux hm hk hmk mA kA kY kX kZ tY tX tZ aY aX aZ nYZ nXZ (G.II2 _ _ _ h1)
    · exact absurd (G.II2 _ _ _ h1) h
  by_cases h1 : G.btw U A V
  · by_cases h2 : G.btw V A W
    · by_cases h3 : G.btw U A W
      · exact (not_opp_three hm (off kU hAU) (off kV hAV) (off kW hAW) ⟨A, mA, h1⟩ ⟨A, mA, h2⟩
          ⟨A, mA, h3⟩).elim
      · exact pair kU kW kV tU tW tV hAU hAW hAV hUW hUV hVW.symm h3
    · exact pair kV kW kU tV tW tU hAV hAW hAU hVW hUV.symm hUW.symm h2
  · exact pair kU kV kW tU tV tW hAU hAV hAW hUV hUW hVW h1

/-- **Theorem 3.9 (Sylvester, Gallai).** A finite set of points that is not contained in a line has
an ordinary line: a line with exactly two of its points. The proof is Coxeter's and uses only
order. -/
theorem sylvester_gallai {S : Set P} (hS : S.Finite) (hnc : ∀ p ∈ G.lines, ¬S ⊆ p) :
    ∃ l ∈ G.lines, ∃ X Y, X ≠ Y ∧ S ∩ l = {X, Y} := by
  -- three points of `S` that are not on one line
  obtain ⟨P₁, h1S⟩ : S.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    subst hcon
    obtain ⟨X, -⟩ := G.I4
    obtain ⟨p, hp, -⟩ := exists_line (G := G) X
    exact hnc p hp (empty_subset p)
  obtain ⟨P₂, h2S, h21⟩ : ∃ X ∈ S, X ≠ P₁ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, h⟩ := exists_line (G := G) P₁
    exact hnc p hp fun X hX => (hcon X hX).symm ▸ h
  obtain ⟨l₁₂, hl12, a1, a2⟩ := G.I2 P₁ P₂ h21.symm
  obtain ⟨P₃, h3S, h3⟩ : ∃ X ∈ S, X ∉ l₁₂ := not_subset.mp (hnc l₁₂ hl12)
  have h23 : P₂ ≠ P₃ := fun e => h3 (e ▸ a2)
  obtain ⟨l₀, hl0, b2, b3⟩ := G.I2 P₂ P₃ h23
  have h10 : P₁ ∉ l₀ := fun h => h3 (by
    rw [G.I3 l₁₂ hl12 l₀ hl0 P₁ P₂ h21.symm a1 a2 h b2]
    exact b3)
  -- a line through `P₁` that meets `l₀` and contains no other point of `S`
  obtain ⟨Q, hQ0, hQ⟩ : ∃ Q ∈ l₀, ∀ X ∈ S, X ≠ P₁ → ∀ l ∈ G.lines, P₁ ∈ l → X ∈ l → Q ∉ l := by
    have hfin : (⋃ X ∈ S,
        {Y | Y ∈ l₀ ∧ X ≠ P₁ ∧ ∃ l ∈ G.lines, P₁ ∈ l ∧ X ∈ l ∧ Y ∈ l}).Finite := by
      refine hS.biUnion fun X _ => Set.Subsingleton.finite ?_
      rintro Y ⟨y0, nX, l, hl, l1, lX, lY⟩ Y' ⟨y0', -, l', hl', l1', lX', lY'⟩
      rw [G.I3 l' hl' l hl P₁ X nX.symm l1' lX' l1 lX] at lY'
      exact meet_unique hl0 hl (fun e => h10 (e ▸ l1)) y0 lY y0' lY'
    obtain ⟨Q, hQ, hQ'⟩ := (infinite_segment (G := G) h23).exists_notMem_finite hfin
    refine ⟨Q, mem_mid hQ hl0 b2 b3, fun X hX nX l hl l1 lX lQ => hQ' ?_⟩
    simp only [mem_iUnion]
    exact ⟨X, hX, mem_mid hQ hl0 b2 b3, nX, l, hl, l1, lX, lQ⟩
  have h1Q : P₁ ≠ Q := fun e => h10 (e ▸ hQ0)
  obtain ⟨m, hm, m1, mQ⟩ := G.I2 P₁ Q h1Q
  have hmS : ∀ X ∈ S, X ∈ m → X = P₁ := fun X hX mX => by
    by_contra nX
    exact hQ X hX nX m hm m1 mX mQ
  -- the points in which `m` meets the lines that join points of `S`; the one nearest to `P₁`
  let 𝒜 : Set P := {A | A ∈ m ∧ A ≠ P₁ ∧ ∃ k ∈ G.lines, P₁ ∉ k ∧ A ∈ k ∧
    ∃ U ∈ S, ∃ V ∈ S, U ≠ V ∧ U ∈ k ∧ V ∈ k}
  have hfin : 𝒜.Finite := by
    refine (hS.biUnion fun U _ => hS.biUnion fun V _ => Set.Subsingleton.finite
      (s := {A | A ∈ m ∧ U ≠ V ∧ ∃ k ∈ G.lines, P₁ ∉ k ∧ A ∈ k ∧ U ∈ k ∧ V ∈ k}) ?_).subset ?_
    · rintro A ⟨mA, nUV, k, hk, k1, kA, kU, kV⟩ A' ⟨mA', -, k', hk', -, kA', kU', kV'⟩
      rw [G.I3 k' hk' k hk U V nUV kU' kV' kU kV] at kA'
      exact meet_unique hm hk (fun e => k1 (e ▸ m1)) mA kA mA' kA'
    · rintro A ⟨mA, -, k, hk, k1, kA, U, hU, V, hV, nUV, kU, kV⟩
      simp only [mem_iUnion]
      exact ⟨U, hU, V, hV, mA, nUV, k, hk, k1, kA, kU, kV⟩
  have hso : IsStrictOrder P fun X Y => G.btw P₁ X Y :=
    { irrefl := fun X h => (G.II1 _ _ _ h).2.1 rfl
      trans := fun X Y Z h1 h2 => (trans h1 h2).2 }
  obtain ⟨⟨A, mA, nA, k, hk, k1, kA, U, hU, V, hV, nUV, kU, kV⟩, -, hmin⟩ :=
    (hfin.wellFoundedOn (r := fun X Y => G.btw P₁ X Y)).has_min univ
      ⟨⟨Q, mQ, h1Q.symm, l₀, hl0, h10, hQ0, P₂, h2S, P₃, h3S, h23, b2, b3⟩, trivial⟩
  have hmin' : ∀ A' ∈ 𝒜, ¬G.btw P₁ A' A := fun A' hA' h => hmin ⟨A', hA'⟩ trivial h
  by_cases h2 : S ∩ k = {U, V}
  · exact ⟨k, hk, U, V, nUV, h2⟩
  -- a third point on the line `k`
  obtain ⟨W, ⟨hW, kW⟩, hWn⟩ : ∃ W ∈ S ∩ k, W ∉ ({U, V} : Set P) := by
    by_contra hcon
    push Not at hcon
    refine h2 (Subset.antisymm hcon ?_)
    rintro X (rfl | rfl)
    · exact ⟨hU, kU⟩
    · exact ⟨hV, kV⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hWn
  have hAS : A ∉ S := fun h => nA (hmS A h mA)
  have nAS : ∀ {X : P}, X ∈ S → A ≠ X := fun hX e => hAS (e ▸ hX)
  have hmk : m ≠ k := fun e => k1 (e ▸ m1)
  obtain ⟨X, Y, Z, sX, sY, sZ, kX, kY, kZ, nZY, hAXY, hAZY⟩ :=
    pick (T := S) hm hk hmk mA kA kU kV kW hU hV hW (nAS hU) (nAS hV) (nAS hW) nUV
      (fun e => hWn.1 e.symm) (fun e => hWn.2 e.symm)
  have nXY : X ≠ Y := (G.II1 _ _ _ hAXY).2.1
  -- the line of `P₁` and `Y` is ordinary
  have n1Y : P₁ ≠ Y := fun e => k1 (e ▸ kY)
  obtain ⟨n, hn, n1, nY⟩ := G.I2 P₁ Y n1Y
  have hnk : n ≠ k := fun e => k1 (e ▸ n1)
  refine ⟨n, hn, P₁, Y, n1Y, Subset.antisymm ?_ ?_⟩
  · rintro T ⟨sT, nT⟩
    by_contra hT
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hT
    obtain ⟨T1, TY⟩ := hT
    have kT : T ∉ k := fun h => TY (meet_unique hn hk hnk nT h nY kY)
    have hfree : G.Free A Y P₁ := free_of_off hk (nAS sY) kA kY k1
    -- a line that joins `T` with a point of `k` does not meet the open segment `P₁A`
    have key : ∀ {B : P}, B ∈ S → B ∈ k → B ≠ Y → ∀ l ∈ G.lines, B ∈ l → T ∈ l →
        P₁ ∉ l ∧ A ∉ l ∧ Y ∉ l ∧ l ≠ k ∧ l ≠ n ∧ ∀ R ∈ l, ¬G.btw P₁ R A := by
      intro B sB kB nBY l hl lB lT
      have hlk : l ≠ k := fun e => kT (e ▸ lT)
      have hln : l ≠ n := fun e => nBY (meet_unique hn hk hnk (e ▸ lB) kB nY kY)
      have l1 : P₁ ∉ l := fun h => T1 (meet_unique hl hn hln lT nT h n1)
      have lA : A ∉ l := fun h => nAS sB (meet_unique hl hk hlk h kA lB kB)
      have lY : Y ∉ l := fun h => nBY (meet_unique hl hk hlk lB kB h kY)
      refine ⟨l1, lA, lY, hlk, hln, fun R lR h => hmin' R ?_ h⟩
      exact ⟨mem_mid h hm m1 mA, (G.II1 _ _ _ h).1.symm, l, hl, l1, lR, B, sB, T, sT,
        fun e => kT (e ▸ kB), lB, lT⟩
    by_cases hPT : G.btw P₁ T Y
    · -- the line `ZT` enters the triangle through `T`
      obtain ⟨l, hl, lZ, lT⟩ := G.I2 Z T fun e => kT (e ▸ kZ)
      obtain ⟨l1, lA, lY, hlk, hln, hno⟩ := key sZ kZ nZY l hl lZ lT
      have hfree' : G.Free P₁ Y A := fun q hq hh => hfree q hq ⟨hh.2.2, hh.2.1, hh.1⟩
      rcases G.II6 P₁ Y A hfree' l hl l1 lY lA T lT hPT with ⟨R, lR, h⟩ | ⟨R, lR, h⟩
      · exact hno R lR h
      · have : R = Z := meet_unique hl hk hlk lR (mem_mid h hk kY kA) lZ kZ
        exact hAZY (G.II2 _ _ _ (this ▸ h))
    · -- the line `XT` enters the triangle through `X`
      obtain ⟨l, hl, lX, lT⟩ := G.I2 X T fun e => kT (e ▸ kX)
      obtain ⟨l1, lA, lY, hlk, hln, hno⟩ := key sX kX nXY l hl lX lT
      rcases G.II6 A Y P₁ hfree l hl lA lY l1 X lX hAXY with ⟨R, lR, h⟩ | ⟨R, lR, h⟩
      · exact hno R lR (G.II2 _ _ _ h)
      · have : R = T := meet_unique hl hn hln lR (mem_mid h hn nY n1) lT nT
        exact hPT (G.II2 _ _ _ (this ▸ h))
  · rintro T (rfl | rfl)
    · exact ⟨h1S, n1⟩
    · exact ⟨sY, nY⟩

/-- A side of a line is convex. -/
theorem side_convex {p : Set P} {X Y Z : P} (h : ¬G.Opp p X Y) (hZ : G.btw X Z Y) :
    ¬G.Opp p X Z := by
  rintro ⟨R, hR, h1⟩
  exact h ⟨R, hR, (trans h1 hZ).2⟩

/-- A plane with the axioms of order has infinitely many points: the plane of Fano, or any other
finite plane, has no order. -/
theorem infinite_plane (G : Plane P) : Infinite P := by
  obtain ⟨A, B, -, hAB, -⟩ := G.I4
  by_contra hcon
  rw [not_infinite_iff_finite] at hcon
  exact infinite_segment (G := G) hAB (toFinite _)

/-- Order geometry carried over by a bijection. -/
def transfer {Q : Type*} (G : Plane P) (e : Q ≃ P) : Plane Q where
  lines := {p | ∃ q ∈ G.lines, p = e ⁻¹' q}
  btw A B C := G.btw (e A) (e B) (e C)
  I1 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨A, hA, B, hB, h⟩ := G.I1 q hq
    exact ⟨e.symm A, by simpa using hA, e.symm B, by simpa using hB, by simpa using h⟩
  I2 A B h := by
    obtain ⟨q, hq, h1, h2⟩ := G.I2 (e A) (e B) (by simpa using h)
    exact ⟨_, ⟨q, hq, rfl⟩, h1, h2⟩
  I3 := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ A B h h1 h2 h3 h4
    rw [G.I3 q hq q' hq' (e A) (e B) (by simpa using h) h1 h2 h3 h4]
  I4 := by
    obtain ⟨A, B, C, hAB, h⟩ := G.I4
    refine ⟨e.symm A, e.symm B, e.symm C, by simpa using hAB, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    simpa using h q hq
  II1 A B C h := by
    obtain ⟨h1, h2, h3, q, hq, h4⟩ := G.II1 _ _ _ h
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, _, ⟨q, hq, rfl⟩, h4⟩
  II2 A B C h := G.II2 _ _ _ h
  II3 A B C h := G.II3 _ _ _ h
  II4 A B h := by
    obtain ⟨C, hC⟩ := G.II4 (e A) (e B) (by simpa using h)
    exact ⟨e.symm C, by simpa using hC⟩
  II5 := by
    rintro _ ⟨q, hq, rfl⟩ A hA B hB C hC h1 h2 h3
    exact G.II5 q hq _ hA _ hB _ hC (by simpa using h1) (by simpa using h2) (by simpa using h3)
  II6 := by
    rintro A B C hf _ ⟨q, hq, rfl⟩ hA hB hC R hR h
    rcases G.II6 (e A) (e B) (e C) (fun p hp hh => hf _ ⟨p, hp, rfl⟩ hh) q hq hA hB hC (e R) hR h
      with
      ⟨X, hX, h1⟩ | ⟨X, hX, h1⟩
    · exact Or.inl ⟨e.symm X, by simpa using hX, by simpa using h1⟩
    · exact Or.inr ⟨e.symm X, by simpa using hX, by simpa using h1⟩

/-- **Half-rays.** A point `O` of a line splits the other points of the line into two classes: `X`
and `Z` are in different ones, and every other point is in the class of exactly one of them. -/
theorem two_rays {p : Set P} (hp : p ∈ G.lines) {O : P} (hO : O ∈ p) :
    ∃ X ∈ p, ∃ Z ∈ p, G.btw X O Z ∧
      ∀ Y ∈ p, Y ≠ O → (¬G.btw X O Y ∧ G.btw Y O Z) ∨ (G.btw X O Y ∧ ¬G.btw Y O Z) := by
  obtain ⟨X, hX, hXO⟩ : ∃ X ∈ p, X ≠ O := by
    obtain ⟨A, hA, B, hB, hAB⟩ := G.I1 p hp
    by_cases h : A = O
    · exact ⟨B, hB, fun e => hAB (h.trans e.symm)⟩
    · exact ⟨A, hA, h⟩
  obtain ⟨Z, hZ⟩ := G.II4 X O hXO
  have hZp := mem_end hZ hp hX hO
  have hZO : Z ≠ O := (G.II1 _ _ _ hZ).2.1.symm
  obtain ⟨E, hE⟩ := exists_off hp
  obtain ⟨l, hl, lO, lE⟩ := G.I2 O E fun e => hE (e ▸ hO)
  have hlp : l ≠ p := fun e => hE (e ▸ lE)
  have off : ∀ {U : P}, U ∈ p → U ≠ O → U ∉ l := fun pU hU lU =>
    hU (meet_unique hl hp hlp lU pU lO hO)
  have key : ∀ {U V : P}, U ∈ p → V ∈ p → (G.Opp l U V ↔ G.btw U O V) := by
    intro U V pU pV
    constructor
    · rintro ⟨R, lR, h⟩
      have : R = O := meet_unique hl hp hlp lR (mem_mid h hp pU pV) lO hO
      exact this ▸ h
    · exact fun h => ⟨O, lO, h⟩
  refine ⟨X, hX, Z, hZp, hZ, fun Y hY hYO => ?_⟩
  by_cases h1 : G.btw X O Y
  · refine Or.inr ⟨h1, fun h2 => ?_⟩
    exact not_opp_three hl (off hX hXO) (off hY hYO) (off hZp hZO) ((key hX hY).2 h1)
      ((key hY hZp).2 h2) ((key hX hZp).2 hZ)
  · rcases opp_split hl (off hX hXO) (off hY hYO) (off hZp hZO) ((key hX hZp).2 hZ) with h2 | h2
    · exact absurd ((key hX hY).1 h2) h1
    · exact Or.inl ⟨h1, (key hY hZp).1 h2⟩

end Plane

/-! ## 5. Models -/

/-- The line `a x + b y = c`. -/
def eqLine (a b c : ℝ) : Set (ℝ × ℝ) := {X | a * X.1 + b * X.2 = c}

theorem sbtw_coord {A B C : ℝ × ℝ} : Sbtw ℝ A B C ↔ A ≠ C ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    B = (A.1 + t * (C.1 - A.1), A.2 + t * (C.2 - A.2)) := by
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  constructor
  · rintro ⟨⟨t, ⟨h0, h1⟩, rfl⟩, h⟩
    refine ⟨h, t, h0, h1, ?_⟩
    rw [AffineMap.lineMap_apply]
    ext <;> simp <;> ring
  · rintro ⟨h, t, h0, h1, rfl⟩
    refine ⟨⟨t, ⟨h0, h1⟩, ?_⟩, h⟩
    rw [AffineMap.lineMap_apply]
    ext <;> simp <;> ring

theorem eqLine_subset {a b c a' b' c' : ℝ} (h : a ≠ 0 ∨ b ≠ 0) {A B X : ℝ × ℝ} (hAB : A ≠ B)
    (hA : A ∈ eqLine a b c) (hB : B ∈ eqLine a b c) (hX : X ∈ eqLine a b c)
    (hA' : A ∈ eqLine a' b' c') (hB' : B ∈ eqLine a' b' c') : X ∈ eqLine a' b' c' := by
  simp only [eqLine, mem_ofPred_eq] at *
  have hD : (X.1 - A.1) * (B.2 - A.2) - (X.2 - A.2) * (B.1 - A.1) = 0 := by
    rcases h with h | h
    · refine (mul_eq_zero.mp ?_).resolve_left h
      linear_combination (B.2 - A.2) * (hX - hA) - (X.2 - A.2) * (hB - hA)
    · refine (mul_eq_zero.mp ?_).resolve_left h
      linear_combination (X.1 - A.1) * (hB - hA) - (B.1 - A.1) * (hX - hA)
  have e1 : (B.1 - A.1) * (a' * X.1 + b' * X.2 - c') = 0 := by
    linear_combination (X.1 - A.1) * (hB' - hA') - b' * hD + (B.1 - A.1) * hA'
  have e2 : (B.2 - A.2) * (a' * X.1 + b' * X.2 - c') = 0 := by
    linear_combination (X.2 - A.2) * (hB' - hA') + a' * hD + (B.2 - A.2) * hA'
  by_cases h1 : B.1 - A.1 = 0
  · have h2 : B.2 - A.2 ≠ 0 := by
      intro h2
      exact hAB (Prod.ext (by linarith) (by linarith))
    linarith [(mul_eq_zero.mp e2).resolve_left h2]
  · linarith [(mul_eq_zero.mp e1).resolve_left h1]

theorem cross_eqLine {a b c : ℝ} {A C : ℝ × ℝ}
    (h : (a * A.1 + b * A.2 - c) * (a * C.1 + b * C.2 - c) < 0) :
    ∃ Q ∈ eqLine a b c, Sbtw ℝ A Q C := by
  have hAC : A ≠ C := by
    rintro rfl
    nlinarith [mul_self_nonneg (a * A.1 + b * A.2 - c)]
  set u := a * A.1 + b * A.2 - c with hu
  set v := a * C.1 + b * C.2 - c with hv
  have huv : u - v ≠ 0 := by
    intro h0
    have : u = v := by linarith
    rw [this] at h
    nlinarith [mul_self_nonneg v]
  refine ⟨(A.1 + u / (u - v) * (C.1 - A.1), A.2 + u / (u - v) * (C.2 - A.2)), ?_,
    sbtw_coord.mpr ⟨hAC, u / (u - v), ?_, ?_, rfl⟩⟩
  · simp only [eqLine, mem_ofPred_eq]
    have e : a * (A.1 + u / (u - v) * (C.1 - A.1)) + b * (A.2 + u / (u - v) * (C.2 - A.2)) =
        (u + c) + u / (u - v) * (v - u) := by
      rw [hu, hv]
      ring
    rw [e]
    field_simp
    ring
  · rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 (by linarith)
    · exact div_pos_of_neg_of_neg h1 (by linarith)
  · rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · rw [div_lt_one_of_neg (by linarith)]
      linarith

/-- **The plane of Descartes is a plane of order geometry**: the lines are given by equations and
"between" is the strict betweenness of Mathlib. -/
def cartesian : Plane (ℝ × ℝ) where
  lines := {p | ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ p = eqLine a b c}
  btw A B C := Sbtw ℝ A B C
  I1 := by
    rintro _ ⟨a, b, c, h, rfl⟩
    have hs : 0 < a ^ 2 + b ^ 2 := by
      rcases h with h | h <;> positivity
    refine ⟨(a * c / (a ^ 2 + b ^ 2), b * c / (a ^ 2 + b ^ 2)), ?_,
      (a * c / (a ^ 2 + b ^ 2) - b, b * c / (a ^ 2 + b ^ 2) + a), ?_, ?_⟩
    · simp only [eqLine, mem_ofPred_eq]
      field_simp
    · simp only [eqLine, mem_ofPred_eq]
      field_simp
      ring
    · intro h0
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only at h1 h2
      rcases h with h | h
      · exact h (by linarith)
      · exact h (by linarith)
  I2 A B h := by
    refine ⟨_, ⟨B.2 - A.2, -(B.1 - A.1), (B.2 - A.2) * A.1 + -(B.1 - A.1) * A.2, ?_, rfl⟩, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact h (Prod.ext (by linarith [hcon.2]) (by linarith [hcon.1]))
    · simp [eqLine]
    · simp only [eqLine, mem_ofPred_eq]
      ring
  I3 := by
    rintro _ ⟨a, b, c, h, rfl⟩ _ ⟨a', b', c', h', rfl⟩ A B hAB h1 h2 h3 h4
    exact Subset.antisymm (fun X hX => eqLine_subset h hAB h1 h2 hX h3 h4)
      fun X hX => eqLine_subset h' hAB h3 h4 hX h1 h2
  I4 := by
    refine ⟨(0, 0), (1, 0), (0, 1), by simp, ?_⟩
    rintro _ ⟨a, b, c, h, rfl⟩ ⟨h1, h2, h3⟩
    simp only [eqLine, mem_ofPred_eq, mul_zero, mul_one, add_zero, zero_add] at h1 h2 h3
    rcases h with h | h
    · exact h (h2.trans h1.symm)
    · exact h (h3.trans h1.symm)
  II1 A B C h := by
    refine ⟨h.left_ne, h.ne_right, h.left_ne_right, ?_⟩
    obtain ⟨hAC, t, -, -, rfl⟩ := sbtw_coord.mp h
    refine ⟨_, ⟨C.2 - A.2, -(C.1 - A.1), (C.2 - A.2) * A.1 + -(C.1 - A.1) * A.2, ?_, rfl⟩,
      ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hAC (Prod.ext (by linarith [hcon.2]) (by linarith [hcon.1]))
    · simp [eqLine]
    · simp only [eqLine, mem_ofPred_eq]
      ring
    · simp only [eqLine, mem_ofPred_eq]
      ring
  II2 A B C h := h.symm
  II3 A B C h h' := h.not_swap_right h'.wbtw
  II4 A B h := by
    refine ⟨(B.1 + (B.1 - A.1), B.2 + (B.2 - A.2)), sbtw_coord.mpr ⟨?_, 1 / 2, by norm_num,
      by norm_num, ?_⟩⟩
    · intro h0
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only at h1 h2
      exact h (Prod.ext (by linarith) (by linarith))
    · ext <;> simp <;> ring
  II5 := by
    rintro _ ⟨a, b, c, h, rfl⟩ A hA B hB C hC hAB hBC hAC
    have hs : a ^ 2 + b ^ 2 ≠ 0 := by
      rcases h with h | h <;> positivity
    have hcol : Collinear ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨A, (-b, a), fun X hX => ?_⟩
      have hX' : a * (X.1 - A.1) + b * (X.2 - A.2) = 0 := by
        simp only [eqLine, mem_ofPred_eq] at hA hB hC
        rcases hX with rfl | rfl | hX
        · ring
        · linear_combination hB - hA
        · rw [mem_singleton_iff.mp hX]
          linear_combination hC - hA
      refine ⟨(-b * (X.1 - A.1) + a * (X.2 - A.2)) / (a ^ 2 + b ^ 2), ?_⟩
      ext
      · simp
        field_simp
        linear_combination a * hX'
      · simp
        field_simp
        linear_combination b * hX'
    rcases hcol.wbtw_or_wbtw_or_wbtw with h1 | h1 | h1
    · exact Or.inl ⟨h1, hAB.symm, hBC⟩
    · exact Or.inr (Or.inl ⟨h1, hBC.symm, hAC.symm⟩)
    · exact Or.inr (Or.inr ⟨h1, hAC, hAB⟩)
  II6 := by
    rintro A B C - _ ⟨a, b, c, h, rfl⟩ hA hB hC R hR hbt
    obtain ⟨-, t, h0, h1, rfl⟩ := sbtw_coord.mp hbt
    simp only [eqLine, mem_ofPred_eq] at hA hB hC hR
    have uA : a * A.1 + b * A.2 - c ≠ 0 := sub_ne_zero.mpr hA
    have uB : a * B.1 + b * B.2 - c ≠ 0 := sub_ne_zero.mpr hB
    have uC : a * C.1 + b * C.2 - c ≠ 0 := sub_ne_zero.mpr hC
    have e : (1 - t) * (a * A.1 + b * A.2 - c) + t * (a * B.1 + b * B.2 - c) = 0 := by
      linear_combination hR
    generalize hu : a * A.1 + b * A.2 - c = u at *
    generalize hv : a * B.1 + b * B.2 - c = v at *
    generalize hw : a * C.1 + b * C.2 - c = w at *
    have huv : u * v < 0 := by
      have h2 : u * ((1 - t) * u + t * v) = 0 := by rw [e, mul_zero]
      have h3 : 0 < (1 - t) * u ^ 2 := mul_pos (by linarith) (by positivity)
      nlinarith
    by_cases hc : u * w < 0
    · exact Or.inl (cross_eqLine (by rw [hu, hw]; exact hc))
    · refine Or.inr (cross_eqLine (by
        rw [hv, hw]
        have h4 : 0 < u * w := lt_of_le_of_ne (not_lt.mp hc) (mul_ne_zero uA uC).symm
        by_contra hcon
        have h5 : 0 ≤ v * w := not_lt.mp hcon
        have h6 : 0 < w ^ 2 := by positivity
        nlinarith [mul_nonneg h4.le h5]))

/-- The open upper hemisphere of the unit sphere. -/
def Cap : Type := {x : ℝ × ℝ × ℝ // x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 ∧ 0 < x.2.2}

/-- The gnomonic projection from the centre: `(x, y, z) ↦ (x/z, y/z)`. -/
noncomputable def gnomonic : Cap ≃ ℝ × ℝ where
  toFun x := (x.1.1 / x.1.2.2, x.1.2.1 / x.1.2.2)
  invFun u := ⟨(u.1 / √(1 + u.1 ^ 2 + u.2 ^ 2), u.2 / √(1 + u.1 ^ 2 + u.2 ^ 2),
    1 / √(1 + u.1 ^ 2 + u.2 ^ 2)), by
      have h : 0 < 1 + u.1 ^ 2 + u.2 ^ 2 := by positivity
      have hr := Real.sqrt_pos.mpr h
      have hr2 := Real.sq_sqrt h.le
      refine ⟨?_, by positivity⟩
      simp only [div_pow, hr2]
      field_simp
      ring⟩
  left_inv := by
    rintro ⟨⟨x, y, z⟩, h1, h2⟩
    simp only at h1 h2
    have e : √(1 + (x / z) ^ 2 + (y / z) ^ 2) = 1 / z := by
      rw [show 1 + (x / z) ^ 2 + (y / z) ^ 2 = (1 / z) ^ 2 by
        field_simp
        linarith]
      exact Real.sqrt_sq (by positivity)
    apply Subtype.ext
    simp only [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      field_simp
    · simp only
      field_simp
    · simp only
      field_simp
  right_inv := by
    rintro ⟨u, v⟩
    have h : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
    have hr := Real.sqrt_pos.mpr h
    refine Prod.ext ?_ ?_
    · simp only
      field_simp
    · simp only
      field_simp

/-- **An open hemisphere is a plane of order geometry**, with the order carried over by the gnomonic
projection. -/
noncomputable def hemisphere : Plane Cap := cartesian.transfer gnomonic

/-- The lines of this plane are the great circles: the projection of `a x + b y = c z` is the line
`a u + b v = c`. -/
theorem gnomonic_line (a b c : ℝ) :
    gnomonic ⁻¹' eqLine a b c = {x : Cap | a * x.1.1 + b * x.1.2.1 = c * x.1.2.2} := by
  ext x
  have hz : x.1.2.2 ≠ 0 := x.2.2.ne'
  change a * (x.1.1 / x.1.2.2) + b * (x.1.2.1 / x.1.2.2) = c ↔
    a * x.1.1 + b * x.1.2.1 = c * x.1.2.2
  constructor
  · intro h
    rw [← h]
    field_simp
  · intro h
    field_simp
    linarith

/-- **No order on a circle.** Let a motion send `A` to `B`, `B` to `C` and `C` to `A`, like the
turn by `120°`. No relation "between" that the motion preserves satisfies II2, II3 and II5. -/
theorem no_circular_order {P : Type*} (btw : P → P → P → Prop) (ρ : P → P) {A B C : P}
    (h1 : ρ A = B) (h2 : ρ B = C) (h3 : ρ C = A)
    (inv : ∀ X Y Z, btw X Y Z → btw (ρ X) (ρ Y) (ρ Z))
    (II2 : ∀ X Y Z, btw X Y Z → btw Z Y X) (II3 : ∀ X Y Z, btw X Y Z → ¬btw X Z Y)
    (II5 : btw A B C ∨ btw B C A ∨ btw C A B) : False := by
  have key : btw A B C → False := fun h => by
    have h4 := inv _ _ _ h
    rw [h1, h2, h3] at h4
    exact II3 _ _ _ h (II2 _ _ _ h4)
  rcases II5 with h | h | h
  · exact key h
  · have h4 := inv _ _ _ h
    rw [h1, h2, h3] at h4
    have h5 := inv _ _ _ h4
    rw [h1, h2, h3] at h5
    exact key h5
  · have h4 := inv _ _ _ h
    rw [h1, h2, h3] at h4
    exact key h4

/-- **The lattice of whole numbers.** Between `(0, 0)` and `(1, 0)` there is no lattice point, and
Pasch's axiom fails: the line `y = x - 1` meets the side from `(0, 0)` to `(2, 0)` in `(1, 0)` and
has no lattice point on the other two open sides of the triangle `(0, 0)`, `(2, 0)`, `(0, 1)`. -/
theorem lattice :
    (¬∃ x y : ℤ, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (x : ℝ) = t ∧ (y : ℝ) = 0) ∧
    ((0 : ℤ) = 1 - 1) ∧
    (¬∃ x y : ℤ, y = x - 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (x : ℝ) = 0 ∧ (y : ℝ) = t) ∧
    ¬∃ x y : ℤ, y = x - 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (x : ℝ) = 2 * (1 - t) ∧ (y : ℝ) = t := by
  have key : ∀ (k : ℤ) (t : ℝ), 0 < t → t < 1 → (k : ℝ) = t → False := by
    intro k t h0 h1 h
    rw [← h] at h0 h1
    have a1 : 0 < k := by exact_mod_cast h0
    have a2 : k < 1 := by exact_mod_cast h1
    omega
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · rintro ⟨x, y, t, h0, h1, h, -⟩
    exact key x t h0 h1 h
  · rintro ⟨x, y, -, t, h0, h1, -, h⟩
    exact key y t h0 h1 h
  · rintro ⟨x, y, -, t, h0, h1, -, h⟩
    exact key y t h0 h1 h

/-- **The smallest model of the axioms of incidence.** Four points, the six pairs as lines and the
four triples as planes: one line through two points, one plane through three points (I2, I3, I5,
I6), a line with two points in a plane lies in it (I7), two planes with a common point have a
second one (I8), no plane contains all four points (I9), and the lines `{0, 1}` and `{2, 3}` are
skew. -/
theorem four_points :
    (∀ A B : Fin 4, A ≠ B →
      (Finset.univ.filter fun l : Finset (Fin 4) => l.card = 2 ∧ A ∈ l ∧ B ∈ l).card = 1) ∧
    (∀ A B C : Fin 4, A ≠ B ∧ B ≠ C ∧ A ≠ C →
      (Finset.univ.filter fun p : Finset (Fin 4) => p.card = 3 ∧ A ∈ p ∧ B ∈ p ∧ C ∈ p).card = 1) ∧
    (∀ l p : Finset (Fin 4), l.card = 2 → p.card = 3 → 2 ≤ (l ∩ p).card → l ⊆ p) ∧
    (∀ p q : Finset (Fin 4), p.card = 3 → q.card = 3 → p ≠ q → 1 ≤ (p ∩ q).card →
      2 ≤ (p ∩ q).card) ∧
    (∀ p : Finset (Fin 4), p.card = 3 → p ≠ Finset.univ) ∧
    ({0, 1} : Finset (Fin 4)) ∩ {2, 3} = ∅ ∧
    ∀ p : Finset (Fin 4), p.card = 3 → ¬({0, 1} ⊆ p ∧ {2, 3} ⊆ p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A lattice point as a point of the plane. -/
def lat (X : ℤ × ℤ) : ℝ × ℝ := (X.1, X.2)

theorem lat_inj {X Y : ℤ × ℤ} (h : lat X = lat Y) : X = Y := by
  simp only [lat, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- The lines of the lattice: the real lines with at least two lattice points. -/
def latticeLines : Set (Set (ℤ × ℤ)) :=
  {p | (∃ A ∈ p, ∃ B ∈ p, A ≠ B) ∧ ∃ q ∈ cartesian.lines, p = lat ⁻¹' q}

/-- **The lattice satisfies every axiom of the plane but Pasch's**: I1–I3 and II1–II5. -/
theorem lattice_axioms :
    (∀ p ∈ latticeLines, ∃ A ∈ p, ∃ B ∈ p, A ≠ B) ∧
    (∀ A B, A ≠ B → ∃! p, p ∈ latticeLines ∧ A ∈ p ∧ B ∈ p) ∧
    (∀ A B C, Sbtw ℝ (lat A) (lat B) (lat C) →
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ∃ p ∈ latticeLines, A ∈ p ∧ B ∈ p ∧ C ∈ p) ∧
    (∀ A B C, Sbtw ℝ (lat A) (lat B) (lat C) → Sbtw ℝ (lat C) (lat B) (lat A)) ∧
    (∀ A B C, Sbtw ℝ (lat A) (lat B) (lat C) → ¬Sbtw ℝ (lat A) (lat C) (lat B)) ∧
    (∀ A B, A ≠ B → ∃ C, Sbtw ℝ (lat A) (lat B) (lat C)) ∧
    ∀ p ∈ latticeLines, ∀ A ∈ p, ∀ B ∈ p, ∀ C ∈ p, A ≠ B → B ≠ C → A ≠ C →
      Sbtw ℝ (lat A) (lat B) (lat C) ∨ Sbtw ℝ (lat B) (lat C) (lat A) ∨
        Sbtw ℝ (lat C) (lat A) (lat B) := by
  have ne : ∀ {A B : ℤ × ℤ}, A ≠ B → lat A ≠ lat B := fun h e => h (lat_inj e)
  refine ⟨fun p hp => hp.1, ?_, ?_, fun A B C h => cartesian.II2 _ _ _ h,
    fun A B C h => cartesian.II3 _ _ _ h, ?_, ?_⟩
  · intro A B h
    obtain ⟨q, hq, qA, qB⟩ := cartesian.I2 _ _ (ne h)
    refine ⟨lat ⁻¹' q, ⟨⟨⟨A, qA, B, qB, h⟩, q, hq, rfl⟩, qA, qB⟩, ?_⟩
    rintro _ ⟨⟨-, q', hq', rfl⟩, pA, pB⟩
    rw [cartesian.I3 q' hq' q hq _ _ (ne h) pA pB qA qB]
  · intro A B C h
    obtain ⟨h1, h2, h3, q, hq, qA, qB, qC⟩ := cartesian.II1 _ _ _ h
    have n1 : A ≠ B := fun e => h1 (e ▸ rfl)
    exact ⟨n1, fun e => h2 (e ▸ rfl), fun e => h3 (e ▸ rfl), lat ⁻¹' q,
      ⟨⟨A, qA, B, qB, n1⟩, q, hq, rfl⟩, qA, qB, qC⟩
  · intro A B h
    refine ⟨(2 * B.1 - A.1, 2 * B.2 - A.2), sbtw_coord.mpr ⟨fun e => ?_, 1 / 2, by norm_num,
      by norm_num, ?_⟩⟩
    · simp only [lat, Prod.mk.injEq, Int.cast_inj] at e
      exact h (Prod.ext (by omega) (by omega))
    · ext <;> simp only [lat] <;> push_cast <;> ring
  · rintro _ ⟨-, q, hq, rfl⟩ A hA B hB C hC h1 h2 h3
    exact cartesian.II5 q hq _ hA _ hB _ hC (ne h1) (ne h2) (ne h3)

/-! ## 6. Nine points without an order -/

/-- The points `(0 : 1 : -a)`, `(-a : 0 : 1)`, `(1 : -a : 0)` with `a³ = 1`: the points of the cubic
`x³ + y³ + z³ = 0` on which its Hessian, `216 x y z`, vanishes. -/
def flex : Set (ℂ × ℂ × ℂ) :=
  {P | ∃ a : ℂ, a ^ 3 = 1 ∧ (P = (0, 1, -a) ∨ P = (-a, 0, 1) ∨ P = (1, -a, 0))}

/-- Three points of the projective plane are on one line when this determinant vanishes. -/
def det3 (P Q R : ℂ × ℂ × ℂ) : ℂ :=
  P.1 * (Q.2.1 * R.2.2 - Q.2.2 * R.2.1) - P.2.1 * (Q.1 * R.2.2 - Q.2.2 * R.1) +
    P.2.2 * (Q.1 * R.2.1 - Q.2.1 * R.1)

/-- **Nine points without an ordinary line.** The line through any two of the nine inflection points
contains a third one, although they are not all on one line: Sylvester's theorem needs the order. -/
theorem no_ordinary_line :
    (∀ P ∈ flex, P.1 ^ 3 + P.2.1 ^ 3 + P.2.2 ^ 3 = 0 ∧ P.1 * P.2.1 * P.2.2 = 0) ∧
    flex.Finite ∧ (∃ P ∈ flex, ∃ Q ∈ flex, ∃ R ∈ flex, det3 P Q R ≠ 0) ∧
    ∀ P ∈ flex, ∀ Q ∈ flex, P ≠ Q → ∃ R ∈ flex, R ≠ P ∧ R ≠ Q ∧ det3 P Q R = 0 := by
  have h0 : ∀ {a : ℂ}, a ^ 3 = 1 → a ≠ 0 := by
    rintro a h rfl
    norm_num at h
  -- the third root of unity
  have third : ∀ {a b : ℂ}, a ^ 3 = 1 → b ^ 3 = 1 → a ≠ b →
      (-a - b) ^ 3 = 1 ∧ -a - b ≠ a ∧ -a - b ≠ b := by
    intro a b ha hb hab
    have e : a ^ 2 + a * b + b ^ 2 = 0 := by
      refine mul_left_cancel₀ (sub_ne_zero.mpr hab) ?_
      linear_combination ha - hb
    refine ⟨by linear_combination (-3 / 2) * (a + b) * e + ha / 2 + hb / 2, fun h => ?_,
      fun h => ?_⟩
    · have : b = -2 * a := by linear_combination -h
      rw [this] at e
      have : a ^ 2 = 0 := by linear_combination e / 3
      exact h0 ha (pow_eq_zero_iff two_ne_zero |>.mp this)
    · have : a = -2 * b := by linear_combination -h
      rw [this] at e
      have : b ^ 2 = 0 := by linear_combination e / 3
      exact h0 hb (pow_eq_zero_iff two_ne_zero |>.mp this)
  have prod : ∀ {a b : ℂ}, a ^ 3 = 1 → b ^ 3 = 1 → (a ^ 2 * b ^ 2) ^ 3 = 1 := by
    intro a b ha hb
    calc (a ^ 2 * b ^ 2) ^ 3 = (a ^ 3) ^ 2 * (b ^ 3) ^ 2 := by ring
      _ = 1 := by rw [ha, hb]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro P ⟨a, ha, rfl | rfl | rfl⟩
    · exact ⟨by linear_combination -ha, by simp⟩
    · exact ⟨by linear_combination -ha, by simp⟩
    · exact ⟨by linear_combination -ha, by simp⟩
  · have hf : {a : ℂ | a ^ 3 = 1}.Finite := by
      refine (Polynomial.nthRootsFinset 3 (1 : ℂ)).finite_toSet.subset fun a ha => ?_
      simpa [Polynomial.mem_nthRootsFinset] using ha
    refine ((hf.image fun a => ((0 : ℂ), (1 : ℂ), -a)).union
      ((hf.image fun a => (-a, (0 : ℂ), (1 : ℂ))).union
        (hf.image fun a => ((1 : ℂ), -a, (0 : ℂ))))).subset ?_
    rintro P ⟨a, ha, h | h | h⟩
    · exact Or.inl ⟨a, ha, h.symm⟩
    · exact Or.inr (Or.inl ⟨a, ha, h.symm⟩)
    · exact Or.inr (Or.inr ⟨a, ha, h.symm⟩)
  · obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
      refine ⟨⟨-1 / 2, √3 / 2⟩, ?_⟩
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      refine Complex.ext ?_ ?_
      · simp [pow_two]
        nlinarith
      · simp [pow_two]
        ring
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    refine ⟨(0, 1, -1), ⟨1, by norm_num, Or.inl rfl⟩, (-1, 0, 1),
      ⟨1, by norm_num, Or.inr (Or.inl rfl)⟩,
      (1, -ω, 0), ⟨ω, hω3, Or.inr (Or.inr rfl)⟩, fun h => ?_⟩
    simp only [det3] at h
    have : ω = 1 := by linear_combination -h
    rw [this] at hω
    norm_num at hω
  · rintro P ⟨a, ha, hP⟩ Q ⟨b, hb, hQ⟩ hPQ
    have pr := prod ha hb
    have e3 : a * b * (a ^ 2 * b ^ 2) = 1 := by
      calc a * b * (a ^ 2 * b ^ 2) = a ^ 3 * b ^ 3 := by ring
        _ = 1 := by rw [ha, hb, one_mul]
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
    · have hab : a ≠ b := fun e => hPQ (by rw [e])
      obtain ⟨t1, t2, t3⟩ := third ha hb hab
      exact ⟨(0, 1, -(-a - b)), ⟨_, t1, Or.inl rfl⟩,
        fun h => t2 (neg_injective (Prod.mk.inj (Prod.mk.inj h).2).2),
        fun h => t3 (neg_injective (Prod.mk.inj (Prod.mk.inj h).2).2), by simp [det3]⟩
    · exact ⟨(1, -(a ^ 2 * b ^ 2), 0), ⟨_, pr, Or.inr (Or.inr rfl)⟩, by simp, by simp,
        by simp only [det3]; linear_combination -e3⟩
    · exact ⟨(-(a ^ 2 * b ^ 2), 0, 1), ⟨_, pr, Or.inr (Or.inl rfl)⟩, by simp, by simp,
        by simp only [det3]; linear_combination e3⟩
    · exact ⟨(1, -(a ^ 2 * b ^ 2), 0), ⟨_, pr, Or.inr (Or.inr rfl)⟩, by simp, by simp,
        by simp only [det3]; linear_combination e3⟩
    · have hab : a ≠ b := fun e => hPQ (by rw [e])
      obtain ⟨t1, t2, t3⟩ := third ha hb hab
      exact ⟨(-(-a - b), 0, 1), ⟨_, t1, Or.inr (Or.inl rfl)⟩,
        fun h => t2 (neg_injective (Prod.mk.inj h).1),
        fun h => t3 (neg_injective (Prod.mk.inj h).1), by simp [det3]⟩
    · exact ⟨(0, 1, -(a ^ 2 * b ^ 2)), ⟨_, pr, Or.inl rfl⟩, by simp, by simp,
        by simp only [det3]; linear_combination -e3⟩
    · exact ⟨(-(a ^ 2 * b ^ 2), 0, 1), ⟨_, pr, Or.inr (Or.inl rfl)⟩, by simp, by simp,
        by simp only [det3]; linear_combination -e3⟩
    · exact ⟨(0, 1, -(a ^ 2 * b ^ 2)), ⟨_, pr, Or.inl rfl⟩, by simp, by simp,
        by simp only [det3]; linear_combination e3⟩
    · have hab : a ≠ b := fun e => hPQ (by rw [e])
      obtain ⟨t1, t2, t3⟩ := third ha hb hab
      exact ⟨(1, -(-a - b), 0), ⟨_, t1, Or.inr (Or.inr rfl)⟩,
        fun h => t2 (neg_injective (Prod.mk.inj (Prod.mk.inj h).2).1),
        fun h => t3 (neg_injective (Prod.mk.inj (Prod.mk.inj h).2).1), by simp [det3]⟩

/-! ## 7. Inside and outside: the parity of a ray -/

/-- When the point is not a vertex and no vertex is on the two rays, the side from `(x₀, y₀)` to
`(x₁, y₁)` meets the positive `x`-axis exactly when the signs are as follows. -/
theorem meets_axis {x₀ y₀ x₁ y₁ : ℝ} (hP : ¬(y₀ = 0 ∧ 0 < x₀)) (hQ : ¬(y₁ = 0 ∧ 0 < x₁)) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y₀ + t * (y₁ - y₀) = 0 ∧ 0 < x₀ + t * (x₁ - x₀)) ↔
      (y₀ < 0 ∧ 0 < y₁ ∧ 0 < x₀ * y₁ - x₁ * y₀) ∨
        (0 < y₀ ∧ y₁ < 0 ∧ x₀ * y₁ - x₁ * y₀ < 0) := by
  constructor
  · rintro ⟨t, h0, h1, hy, hx⟩
    have hD : x₀ * y₁ - x₁ * y₀ = (x₀ + t * (x₁ - x₀)) * (y₁ - y₀) := by
      linear_combination -(x₁ - x₀) * hy
    rcases lt_trichotomy y₀ 0 with h | h | h
    · have h3 : 0 < y₁ := by
        by_contra hc
        push Not at hc
        have h4 : t = 1 := by
          by_contra hne
          have : t < 1 := lt_of_le_of_ne h1 hne
          nlinarith
        rw [h4] at hy hx
        exact hQ ⟨by linarith, by linarith⟩
      refine Or.inl ⟨h, h3, ?_⟩
      rw [hD]
      exact mul_pos hx (by linarith)
    · exfalso
      have hx0 : x₀ ≤ 0 := by
        by_contra hc
        exact hP ⟨h, not_le.mp hc⟩
      rw [h] at hy
      have h5 : t * y₁ = 0 := by linarith
      rcases mul_eq_zero.mp h5 with h6 | h6
      · rw [h6] at hx
        linarith
      · have hx1 : x₁ ≤ 0 := by
          by_contra hc
          exact hQ ⟨h6, not_le.mp hc⟩
        nlinarith
    · have h3 : y₁ < 0 := by
        by_contra hc
        push Not at hc
        have h4 : t = 1 := by
          by_contra hne
          have : t < 1 := lt_of_le_of_ne h1 hne
          nlinarith
        rw [h4] at hy hx
        exact hQ ⟨by linarith, by linarith⟩
      refine Or.inr ⟨h, h3, ?_⟩
      rw [hD]
      exact mul_neg_of_pos_of_neg hx (by linarith)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have h4 : 0 < y₁ - y₀ := by linarith
      refine ⟨-y₀ / (y₁ - y₀), (div_pos (by linarith) h4).le, ?_, ?_, ?_⟩
      · rw [div_le_one h4]
        linarith
      · field_simp
        ring
      · have : x₀ + -y₀ / (y₁ - y₀) * (x₁ - x₀) = (x₀ * y₁ - x₁ * y₀) / (y₁ - y₀) := by
          field_simp
          ring
        rw [this]
        exact div_pos h3 h4
    · have h4 : 0 < y₀ - y₁ := by linarith
      have h5 : y₀ - y₁ ≠ 0 := h4.ne'
      refine ⟨y₀ / (y₀ - y₁), (div_pos h1 h4).le, ?_, ?_, ?_⟩
      · rw [div_le_one h4]
        linarith
      · field_simp
        ring
      · have : x₀ + y₀ / (y₀ - y₁) * (x₁ - x₀) = -(x₀ * y₁ - x₁ * y₀) / (y₀ - y₁) := by
          field_simp
          ring
        rw [this]
        exact div_pos (by linarith) h4

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sign_table : ∀ a₀ b₀ a₁ b₁ d : SignType,
    ¬(b₀ = 0 ∧ a₀ = 1) → ¬(a₀ = 0 ∧ b₀ = 1) → ¬(b₁ = 0 ∧ a₁ = 1) → ¬(a₁ = 0 ∧ b₁ = 1) →
    ¬(a₀ = 0 ∧ b₀ = 0) → ¬(a₁ = 0 ∧ b₁ = 0) →
    (a₀ * b₁ = 1 → a₁ * b₀ ≠ 1 → d = 1) → (a₀ * b₁ ≠ -1 → a₁ * b₀ = -1 → d = 1) →
    (a₀ * b₁ = -1 → a₁ * b₀ ≠ -1 → d = -1) → (a₀ * b₁ ≠ 1 → a₁ * b₀ = 1 → d = -1) →
    (d = 0 → b₀ = -1 → b₁ ≠ 1) → (d = 0 → b₀ = 1 → b₁ ≠ -1) →
    (d = 0 → a₀ = -1 → a₁ ≠ 1) → (d = 0 → a₀ = 1 → a₁ ≠ -1) →
    (((b₀ = -1 ∧ b₁ = 1 ∧ d = 1) ∨ (b₀ = 1 ∧ b₁ = -1 ∧ d = -1) ↔
      (a₀ = -1 ∧ a₁ = 1 ∧ d = -1) ∨ (a₀ = 1 ∧ a₁ = -1 ∧ d = 1)) ↔
      (a₀ = 1 ∧ b₀ = 1 ↔ a₁ = 1 ∧ b₁ = 1)) := by
  decide

/-- **One side.** A side that avoids the vertex of the angle meets both arms or none when its ends
are both inside the angle or both outside; otherwise it meets exactly one. -/
theorem step_parity {x₀ y₀ x₁ y₁ : ℝ} (h1 : ¬(y₀ = 0 ∧ 0 < x₀)) (h2 : ¬(x₀ = 0 ∧ 0 < y₀))
    (h3 : ¬(y₁ = 0 ∧ 0 < x₁)) (h4 : ¬(x₁ = 0 ∧ 0 < y₁))
    (hO : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ¬(x₀ + t * (x₁ - x₀) = 0 ∧ y₀ + t * (y₁ - y₀) = 0)) :
    ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y₀ + t * (y₁ - y₀) = 0 ∧ 0 < x₀ + t * (x₁ - x₀)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x₀ + t * (x₁ - x₀) = 0 ∧ 0 < y₀ + t * (y₁ - y₀)) ↔
      (0 < x₀ ∧ 0 < y₀ ↔ 0 < x₁ ∧ 0 < y₁) := by
  rw [meets_axis h1 h3, meets_axis h2 h4]
  have e : y₀ * x₁ - y₁ * x₀ = -(x₀ * y₁ - x₁ * y₀) := by ring
  rw [e, neg_pos, neg_neg_iff_pos]
  have z1 : ¬(x₀ = 0 ∧ y₀ = 0) := fun h => hO 0 le_rfl zero_le_one (by simpa using h)
  have z2 : ¬(x₁ = 0 ∧ y₁ = 0) := fun h => hO 1 zero_le_one le_rfl (by simpa using h)
  -- on a segment that crosses an axis the determinant does not vanish
  have key : ∀ {a b a' b' : ℝ}, a * b' - a' * b = 0 → b * b' < 0 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a + t * (a' - a) = 0 ∧ b + t * (b' - b) = 0 := by
    intro a b a' b' h0 hbb
    have hne : b - b' ≠ 0 := fun h => by
      rw [sub_eq_zero.mp h] at hbb
      nlinarith [mul_self_nonneg b']
    refine ⟨b / (b - b'), ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · exact div_nonneg_of_nonpos (by nlinarith) h.le
      · exact div_nonneg (by nlinarith) h.le
    · rcases lt_or_gt_of_ne hne with h | h
      · rw [div_le_one_of_neg h]
        nlinarith
      · rw [div_le_one h]
        nlinarith
    · field_simp
      linear_combination -h0
    · field_simp
      ring
  have k1 : x₀ * y₁ - x₁ * y₀ = 0 → ¬y₀ * y₁ < 0 := fun h0 hn => by
    obtain ⟨t, t0, t1, ha, hb⟩ := key h0 hn
    exact hO t t0 t1 ⟨ha, hb⟩
  have k2 : x₀ * y₁ - x₁ * y₀ = 0 → ¬x₀ * x₁ < 0 := fun h0 hn => by
    obtain ⟨t, t0, t1, hb, ha⟩ := key (a := y₀) (b := x₀) (a' := y₁) (b' := x₁) (by linarith) hn
    exact hO t t0 t1 ⟨ha, hb⟩
  have T := sign_table (SignType.sign x₀) (SignType.sign y₀) (SignType.sign x₁) (SignType.sign y₁)
    (SignType.sign (x₀ * y₁ - x₁ * y₀))
  simp only [← sign_mul, sign_eq_one_iff, sign_eq_neg_one_iff, sign_eq_zero_iff, ne_eq, not_lt] at T
  exact T h1 h2 h3 h4 z1 z2 (fun p q => by linarith) (fun p q => by linarith)
    (fun p q => by linarith) (fun p q => by linarith)
    (fun p q => not_lt.mp fun r => k1 p (mul_neg_of_neg_of_pos q r))
    (fun p q => not_lt.mp fun r => k1 p (mul_neg_of_pos_of_neg q r))
    (fun p q => not_lt.mp fun r => k2 p (mul_neg_of_neg_of_pos q r))
    (fun p q => not_lt.mp fun r => k2 p (mul_neg_of_pos_of_neg q r))

/-- The side `PQ` meets the ray from `O` in the direction `u`. -/
def Meets (O u P Q : ℝ × ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ O + r • u ∈ segment ℝ P Q

/-- The determinant of two vectors of the plane. -/
def det2 (u w : ℝ × ℝ) : ℝ := u.1 * w.2 - u.2 * w.1

theorem mem_segment_coord {X P Q : ℝ × ℝ} : X ∈ segment ℝ P Q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    X.1 = P.1 + t * (Q.1 - P.1) ∧ X.2 = P.2 + t * (Q.2 - P.2) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp, by simp⟩
  · rintro ⟨t, h0, h1, e1, e2⟩
    exact ⟨t, ⟨h0, h1⟩, Prod.ext (by simp [e1]) (by simp [e2])⟩

theorem meets_iff {O u w P Q : ℝ × ℝ} (hd : 0 < det2 u w) :
    Meets O u P Q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      det2 u (P - O) + t * (det2 u (Q - O) - det2 u (P - O)) = 0 ∧
      0 < det2 (P - O) w + t * (det2 (Q - O) w - det2 (P - O) w) := by
  simp only [Meets, mem_segment_coord, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd ⊢
  constructor
  · rintro ⟨r, hr, t, h0, h1, e1, e2⟩
    refine ⟨t, h0, h1, by linear_combination u.2 * e1 - u.1 * e2, ?_⟩
    have := mul_pos hr hd
    have e : (P.1 - O.1) * w.2 - (P.2 - O.2) * w.1 + t * ((Q.1 - O.1) * w.2 - (Q.2 - O.2) * w.1 -
        ((P.1 - O.1) * w.2 - (P.2 - O.2) * w.1)) = r * (u.1 * w.2 - u.2 * w.1) := by
      linear_combination -w.2 * e1 + w.1 * e2
    rw [e]
    exact this
  · rintro ⟨t, h0, h1, e1, e2⟩
    refine ⟨_, div_pos e2 hd, t, h0, h1, ?_, ?_⟩ <;> refine mul_left_cancel₀ hd.ne' ?_ <;>
      rw [mul_add, div_mul_eq_mul_div, mul_div_cancel₀ _ hd.ne']
    · linear_combination -w.1 * e1
    · linear_combination -w.2 * e1

theorem meets_iff' {O u w P Q : ℝ × ℝ} (hd : 0 < det2 u w) :
    Meets O w P Q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      det2 (P - O) w + t * (det2 (Q - O) w - det2 (P - O) w) = 0 ∧
      0 < det2 u (P - O) + t * (det2 u (Q - O) - det2 u (P - O)) := by
  simp only [Meets, mem_segment_coord, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd ⊢
  constructor
  · rintro ⟨r, hr, t, h0, h1, e1, e2⟩
    refine ⟨t, h0, h1, by linear_combination w.1 * e2 - w.2 * e1, ?_⟩
    have := mul_pos hr hd
    have e : u.1 * (P.2 - O.2) - u.2 * (P.1 - O.1) + t * (u.1 * (Q.2 - O.2) - u.2 * (Q.1 - O.1) -
        (u.1 * (P.2 - O.2) - u.2 * (P.1 - O.1))) = r * (u.1 * w.2 - u.2 * w.1) := by
      linear_combination u.2 * e1 - u.1 * e2
    rw [e]
    exact this
  · rintro ⟨t, h0, h1, e1, e2⟩
    refine ⟨_, div_pos e2 hd, t, h0, h1, ?_, ?_⟩ <;> refine mul_left_cancel₀ hd.ne' ?_ <;>
      rw [mul_add, div_mul_eq_mul_div, mul_div_cancel₀ _ hd.ne']
    · linear_combination -u.1 * e1
    · linear_combination -u.2 * e1

open Classical in
/-- The number of sides of the polygon `v 0, v 1, …, v n` that meet the ray from `O` in the
direction `u`. -/
noncomputable def crossings (v : ℕ → ℝ × ℝ) (n : ℕ) (O u : ℝ × ℝ) : ℕ :=
  ((Finset.range n).filter fun i => Meets O u (v i) (v (i + 1))).card

theorem parity_aux {n : ℕ} {v : ℕ → ℝ × ℝ} (hv : v n = v 0) {O u w : ℝ × ℝ} (hd : 0 < det2 u w)
    (hO : ∀ i < n, O ∉ segment ℝ (v i) (v (i + 1)))
    (h1 : ∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • u)
    (h2 : ∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • w) :
    crossings v n O u % 2 = crossings v n O w % 2 := by
  classical
  let f : ℕ → ZMod 2 := fun i => if 0 < det2 (v i - O) w ∧ 0 < det2 u (v i - O) then 1 else 0
  have hd' : det2 u w ≠ 0 := hd.ne'
  -- a vertex is not on the two rays
  have a1 : ∀ i ≤ n, ¬(det2 u (v i - O) = 0 ∧ 0 < det2 (v i - O) w) := by
    rintro i hi ⟨e1, e2⟩
    refine h1 i hi _ (div_pos e2 hd) ?_
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at e1 hd' ⊢
    refine Prod.ext ?_ ?_ <;> refine mul_left_cancel₀ hd' ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [mul_add, div_mul_eq_mul_div, mul_div_cancel₀ _ hd']
      linear_combination w.1 * e1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [mul_add, div_mul_eq_mul_div, mul_div_cancel₀ _ hd']
      linear_combination w.2 * e1
  have a2 : ∀ i ≤ n, ¬(det2 (v i - O) w = 0 ∧ 0 < det2 u (v i - O)) := by
    rintro i hi ⟨e1, e2⟩
    refine h2 i hi _ (div_pos e2 hd) ?_
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at e1 hd' ⊢
    refine Prod.ext ?_ ?_ <;> refine mul_left_cancel₀ hd' ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [mul_add, div_mul_eq_mul_div, mul_div_cancel₀ _ hd']
      linear_combination u.1 * e1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [mul_add, div_mul_eq_mul_div, mul_div_cancel₀ _ hd']
      linear_combination u.2 * e1
  have step : ∀ i ∈ Finset.range n, ((if Meets O u (v i) (v (i + 1)) then 1 else 0 : ZMod 2) -
      if Meets O w (v i) (v (i + 1)) then 1 else 0) = f (i + 1) - f i := by
    intro i hi
    have hin := Finset.mem_range.mp hi
    have S := step_parity (a1 i hin.le) (a2 i hin.le) (a1 (i + 1) hin) (a2 (i + 1) hin)
      (fun t t0 t1 h => hO i hin (mem_segment_coord.mpr ⟨t, t0, t1, by
        have e1 := h.1
        have e2 := h.2
        simp only [det2, Prod.fst_sub, Prod.snd_sub] at e1 e2 hd'
        refine mul_left_cancel₀ hd' ?_
        linear_combination -u.1 * e1 - w.1 * e2, by
        have e1 := h.1
        have e2 := h.2
        simp only [det2, Prod.fst_sub, Prod.snd_sub] at e1 e2 hd'
        refine mul_left_cancel₀ hd' ?_
        linear_combination -u.2 * e1 - w.2 * e2⟩))
    rw [← meets_iff hd, ← meets_iff' hd] at S
    simp only [f]
    by_cases b1 : Meets O u (v i) (v (i + 1)) <;> by_cases b2 : Meets O w (v i) (v (i + 1)) <;>
      by_cases b3 : 0 < det2 (v i - O) w ∧ 0 < det2 u (v i - O) <;>
      by_cases b4 : 0 < det2 (v (i + 1) - O) w ∧ 0 < det2 u (v (i + 1) - O) <;>
      simp only [b1, b2, b3, b4, and_self, ite_true, ite_false, true_iff,
        iff_true] at S ⊢ <;>
      decide
  have hs := Finset.sum_congr rfl step
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib, ← Finset.natCast_card_filter,
    ← Finset.natCast_card_filter] at hs
  have h0 : f n - f 0 = 0 := by
    simp only [f, hv, sub_self]
  rw [h0, sub_eq_zero] at hs
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hs

/-- **Theorems 6.1 and 6.2 (the even–odd rule).** Let `v 0, …, v n = v 0` be a closed polygon and
`O` a point on none of its sides. The number of sides that a ray from `O` through no vertex meets
is even for every such ray or odd for every such ray. -/
theorem ray_parity {n : ℕ} {v : ℕ → ℝ × ℝ} (hv : v n = v 0) {O u w : ℝ × ℝ} (hu : u ≠ 0)
    (hw : w ≠ 0) (hO : ∀ i < n, O ∉ segment ℝ (v i) (v (i + 1)))
    (h1 : ∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • u)
    (h2 : ∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • w) :
    crossings v n O u % 2 = crossings v n O w % 2 := by
  have gen : ∀ {a b : ℝ × ℝ}, det2 a b ≠ 0 → (∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • a) →
      (∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • b) →
      crossings v n O a % 2 = crossings v n O b % 2 := by
    intro a b hab ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · have : 0 < det2 b a := by
        have e : det2 b a = -det2 a b := by
          simp only [det2]
          ring
        rw [e]
        linarith
      exact (parity_aux hv this hO hb ha).symm
    · exact parity_aux hv h hO ha hb
  by_cases hd : det2 u w = 0
  · -- the two rays are on one line: compare both with a third ray
    have hu2 : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      by_contra hc
      have h3 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h4 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact hu (Prod.ext h3 h4)
    obtain ⟨s, hs, hsn⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite
      ((Finset.range (n + 1)).finite_toSet.image fun i =>
        det2 u (v i - O) / (u.1 * (v i - O).1 + u.2 * (v i - O).2))
    have hs0 : (0 : ℝ) < s := hs
    let e : ℝ × ℝ := (u.1 - s * u.2, u.2 + s * u.1)
    have he : ∀ i ≤ n, ∀ r : ℝ, 0 < r → v i ≠ O + r • e := by
      intro i hi r hr h
      refine hsn ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      have h3 : v i - O = r • e := by rw [h, add_sub_cancel_left]
      simp only [h3, det2, e, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h5 : r * (u.1 ^ 2 + u.2 ^ 2) ≠ 0 := (mul_pos hr hu2).ne'
      rw [div_eq_iff (by
        intro h6
        exact h5 (by linear_combination h6))]
      ring
    have e1 : det2 u e ≠ 0 := by
      have : det2 u e = s * (u.1 ^ 2 + u.2 ^ 2) := by
        simp only [det2, e]
        ring
      rw [this]
      exact (mul_pos hs0 hu2).ne'
    have e2 : det2 w e ≠ 0 := by
      intro h3
      have h4 : w = 0 := by
        simp only [det2, e] at h3 hd
        have a1 : w.1 * (s * (u.1 ^ 2 + u.2 ^ 2)) = 0 := by
          linear_combination u.1 * h3 + (u.1 - s * u.2) * hd
        have a2 : w.2 * (s * (u.1 ^ 2 + u.2 ^ 2)) = 0 := by
          linear_combination u.2 * h3 + (u.2 + s * u.1) * hd
        have a3 := (mul_pos hs0 hu2).ne'
        exact Prod.ext ((mul_eq_zero.mp a1).resolve_right a3) ((mul_eq_zero.mp a2).resolve_right a3)
      exact hw h4
    exact (gen e1 h1 he).trans (gen e2 h2 he).symm
  · exact gen hd h1 h2

/-! ## 8. Orientation -/

/-- Twice the signed area of the triangle `X Y Z`: positive when the triangle is run through against
the clock. -/
def side (X Y Z : ℝ × ℝ) : ℝ := (X.1 - Z.1) * (Y.2 - Z.2) - (X.2 - Z.2) * (Y.1 - Z.1)

/-- **Sides by a sign.** The line through `C` and `D` separates `A` and `B` when the triangles `C D
A` and `C D B` are run through in different senses. -/
theorem opp_iff_side {A B C D : ℝ × ℝ} (hCD : C ≠ D) :
    {X | side C D X = 0} ∈ cartesian.lines ∧ (side C D A ≠ 0 → side C D B ≠ 0 →
      (cartesian.Opp {X | side C D X = 0} A B ↔ side C D A * side C D B < 0)) := by
  have hab : C.2 - D.2 ≠ 0 ∨ D.1 - C.1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hCD (Prod.ext (by linarith [h.2]) (by linarith [h.1]))
  refine ⟨⟨C.2 - D.2, D.1 - C.1, (C.2 - D.2) * D.1 + (D.1 - C.1) * D.2, hab, ?_⟩, fun hA hB => ?_⟩
  · ext X
    simp only [side, eqLine, mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  · constructor
    · rintro ⟨R, hR, h⟩
      obtain ⟨-, t, h0, h1, rfl⟩ := sbtw_coord.mp h
      have e : (1 - t) * side C D A + t * side C D B = 0 := by
        simp only [side, mem_ofPred_eq] at hR ⊢
        linear_combination hR
      have e2 : (1 - t) * side C D A ^ 2 = -t * (side C D A * side C D B) := by
        linear_combination side C D A * e
      have : 0 < (1 - t) * side C D A ^ 2 := by
        have := pow_pos (abs_pos.mpr hA) 2
        rw [sq_abs] at this
        exact mul_pos (by linarith) this
      nlinarith
    · intro h
      have hne : side C D A - side C D B ≠ 0 := fun e => by
        rw [sub_eq_zero.mp e] at h
        nlinarith [mul_self_nonneg (side C D B)]
      have hAB : A ≠ B := by
        rintro rfl
        exact hne (sub_self _)
      set t := side C D A / (side C D A - side C D B) with ht
      have h0 : 0 < t := by
        rcases lt_or_gt_of_ne hne with h2 | h2
        · exact div_pos_of_neg_of_neg (by nlinarith) h2
        · exact div_pos (by nlinarith) h2
      have h1 : t < 1 := by
        rcases lt_or_gt_of_ne hne with h2 | h2
        · rw [ht, div_lt_one_of_neg h2]
          nlinarith
        · rw [ht, div_lt_one h2]
          nlinarith
      refine ⟨(A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2)), ?_,
        sbtw_coord.mpr ⟨hAB, t, h0, h1, rfl⟩⟩
      have e : t * (side C D A - side C D B) = side C D A := div_mul_cancel₀ _ hne
      simp only [side, mem_ofPred_eq] at e ⊢
      linear_combination -e

/-- **The sign rules of §9.** For three points off a line, the number of pairs on different sides
is even; for four points of the plane, no three on a line, the product of the three signs is
negative. -/
theorem sign_rules {A B C D : ℝ × ℝ} :
    (∀ P Q : ℝ × ℝ, side P Q A ≠ 0 → side P Q B ≠ 0 → side P Q C ≠ 0 →
      0 < (side P Q A * side P Q B) * (side P Q B * side P Q C) * (side P Q C * side P Q A)) ∧
    (side A B D ≠ 0 → side B C D ≠ 0 → side C A D ≠ 0 →
      (side C D A * side C D B) * (side A D B * side A D C) * (side B D C * side B D A) < 0) := by
  have sq : ∀ {x : ℝ}, x ≠ 0 → 0 < x ^ 2 := fun h => by
    have := pow_pos (abs_pos.mpr h) 2
    rwa [sq_abs] at this
  constructor
  · intro P Q h1 h2 h3
    have e : (side P Q A * side P Q B) * (side P Q B * side P Q C) * (side P Q C * side P Q A) =
        (side P Q A * side P Q B * side P Q C) ^ 2 := by ring
    rw [e]
    exact sq (mul_ne_zero (mul_ne_zero h1 h2) h3)
  · intro h1 h2 h3
    have e : (side C D A * side C D B) * (side A D B * side A D C) * (side B D C * side B D A) =
        -(side A B D * side B C D * side C A D) ^ 2 := by
      simp only [side]
      ring
    rw [e]
    linarith [sq (mul_ne_zero (mul_ne_zero h1 h2) h3)]

/-- One step of a chain, `A B C → B C D`: the orientation changes when `BC` separates `A` and `D`.
-/
theorem chain_step (A B C D : ℝ × ℝ) : side A B C * side B C D = side B C A * side B C D := by
  simp only [side]
  ring

open Classical in
/-- The number of reversals in the first `n` steps of a chain. -/
noncomputable def reversals (A : ℕ → ℝ × ℝ) (n : ℕ) : ℕ :=
  Nat.count (fun i =>
    side (A (i + 1)) (A (i + 2)) (A i) * side (A (i + 1)) (A (i + 2)) (A (i + 3)) < 0) n

/-- **The parity of a chain.** The last triangle has the orientation of the first one exactly when
the number of reversals is even. -/
theorem chain_parity {A : ℕ → ℝ × ℝ} (h : ∀ i, side (A i) (A (i + 1)) (A (i + 2)) ≠ 0) (n : ℕ) :
    Even (reversals A n) ↔
      (0 < side (A n) (A (n + 1)) (A (n + 2)) ↔ 0 < side (A 0) (A 1) (A 2)) := by
  classical
  induction n with
  | zero => simp [reversals]
  | succ n ih =>
    have e := chain_step (A n) (A (n + 1)) (A (n + 2)) (A (n + 3))
    have h1 := h n
    have h2 := h (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring] at h2 ⊢
    unfold reversals at ih ⊢
    rw [Nat.count_succ, ← e]
    split_ifs with h3
    · rw [Nat.even_add_one, ih]
      rcases lt_or_gt_of_ne h1 with h4 | h4 <;> rcases lt_or_gt_of_ne h2 with h5 | h5
      · nlinarith
      · simp [h4.not_gt, h5]
      · simp [h4, h5.not_gt]
      · nlinarith
    · rw [add_zero, ih]
      rcases lt_or_gt_of_ne h1 with h4 | h4 <;> rcases lt_or_gt_of_ne h2 with h5 | h5
      · simp [h4.not_gt, h5.not_gt]
      · exact absurd (mul_neg_of_neg_of_pos h4 h5) h3
      · exact absurd (mul_neg_of_pos_of_neg h4 h5) h3
      · simp [h4, h5]

/-- **Theorem 9.6.** A closed chain has an even number of reversals. -/
theorem closed_chain {A : ℕ → ℝ × ℝ} (h : ∀ i, side (A i) (A (i + 1)) (A (i + 2)) ≠ 0) {n : ℕ}
    (h0 : A n = A 0) (h1 : A (n + 1) = A 1) (h2 : A (n + 2) = A 2) : Even (reversals A n) := by
  rw [chain_parity h, h0, h1, h2]

/-- **Theorem 9.9.** A permutation of the three points keeps the orientation when it is even. -/
theorem side_perm (σ : Equiv.Perm (Fin 3)) (A : Fin 3 → ℝ × ℝ) :
    side (A (σ 0)) (A (σ 1)) (A (σ 2)) = (Equiv.Perm.sign σ : ℤ) * side (A 0) (A 1) (A 2) := by
  have h : ∀ B : Fin 3 → ℝ × ℝ, side (B 0) (B 1) (B 2) =
      Matrix.det (Matrix.of fun i => ![(B i).1, (B i).2, 1]) := by
    intro B
    simp [side, Matrix.det_fin_three]
    ring
  rw [h (fun i => A (σ i)), h A]
  exact Matrix.det_permute σ (Matrix.of fun i => ![(A i).1, (A i).2, 1])

/-- Six times the signed volume of the tetrahedron `X Y Z W`. -/
def vol (X Y Z W : ℝ × ℝ × ℝ) : ℝ :=
  (X.1 - W.1) * ((Y.2.1 - W.2.1) * (Z.2.2 - W.2.2) - (Y.2.2 - W.2.2) * (Z.2.1 - W.2.1)) -
    (X.2.1 - W.2.1) * ((Y.1 - W.1) * (Z.2.2 - W.2.2) - (Y.2.2 - W.2.2) * (Z.1 - W.1)) +
    (X.2.2 - W.2.2) * ((Y.1 - W.1) * (Z.2.1 - W.2.1) - (Y.2.1 - W.2.1) * (Z.1 - W.1))

/-- **The rule of space is the opposite one**: the step `A B C D → B C D E` changes the orientation
when `A` and `E` are on the *same* side of the plane `BCD`. -/
theorem chain_step_space (A B C D E : ℝ × ℝ × ℝ) :
    vol A B C D * vol B C D E = -(vol B C D A * vol B C D E) := by
  simp only [vol]
  ring

/-! ## 9. Counting -/

/-- **Regions.** The `(n + 1)`-st line in general position is cut by the others into `n + 1`
pieces, and each piece adds a region; the `(n + 1)`-st plane is cut into `R₂(n)` pieces. The two
recursions have the solutions of the text. -/
theorem regions {R₂ R₃ : ℕ → ℚ} (h0 : R₂ 0 = 1) (h1 : ∀ n, R₂ (n + 1) = R₂ n + (n + 1))
    (k0 : R₃ 0 = 1) (k1 : ∀ n, R₃ (n + 1) = R₃ n + R₂ n) (n : ℕ) :
    R₂ n = ((n : ℚ) ^ 2 + n + 2) / 2 ∧ R₃ n = ((n : ℚ) ^ 3 + 5 * n + 6) / 6 := by
  have h2 : ∀ n, R₂ n = ((n : ℚ) ^ 2 + n + 2) / 2 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [h1, ih]
      push_cast
      ring
  refine ⟨h2 n, ?_⟩
  induction n with
  | zero => simp [k0]
  | succ n ih =>
    rw [k1, ih, h2]
    push_cast
    ring

/-- The triangle and the tetrahedron: `7` and `15` regions. -/
theorem regions_numbers : ((3 : ℚ) ^ 2 + 3 + 2) / 2 = 7 ∧ ((4 : ℚ) ^ 3 + 5 * 4 + 6) / 6 = 15 ∧
    1 + 3 + 3 = 7 ∧ 1 + 4 + 6 + 4 = 15 := by
  norm_num

/-- **The five regular polyhedra.** With `p, q ≥ 3` the inequality `(p - 2)(q - 2) < 4` has exactly
five solutions. -/
theorem five_solids {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p - 2) * (q - 2) < 4 ↔
      (p, q) ∈ ({(3, 3), (4, 3), (3, 4), (5, 3), (3, 5)} : Finset (ℕ × ℕ)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  have e1 : 3 + a - 2 = a + 1 := by omega
  have e2 : 3 + b - 2 = b + 1 := by omega
  rw [e1, e2]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have ha : a ≤ 2 := by nlinarith
    have hb : b ≤ 2 := by nlinarith
    interval_cases a <;> interval_cases b <;> simp_all
  · intro h
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> simp_all

/-- The counts of a regular polyhedron from `p F = 2E = q V` and Euler's formula. -/
theorem solid_counts {p q V E F : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) (h1 : p * F = 2 * E)
    (h2 : q * V = 2 * E) (h3 : V - E + F = 2) (hD : 4 - (p - 2) * (q - 2) ≠ 0) :
    E = 2 * p * q / (4 - (p - 2) * (q - 2)) ∧ V = 4 * p / (4 - (p - 2) * (q - 2)) ∧
      F = 4 * q / (4 - (p - 2) * (q - 2)) := by
  have e : E * (4 - (p - 2) * (q - 2)) = 2 * p * q := by
    linear_combination p * q * h3 - p * h2 - q * h1
  have hE : E = 2 * p * q / (4 - (p - 2) * (q - 2)) := by
    rw [eq_div_iff hD]
    exact e
  refine ⟨hE, ?_, ?_⟩
  · rw [eq_div_iff hD]
    refine mul_left_cancel₀ hq ?_
    linear_combination (4 - (p - 2) * (q - 2)) * h2 + 2 * e
  · rw [eq_div_iff hD]
    refine mul_left_cancel₀ hp ?_
    linear_combination (4 - (p - 2) * (q - 2)) * h1 + 2 * e

/-- The numbers of the text: the icosahedron, the torus of Császár, a ball with pentagons and
hexagons, and the surface of genus two with ten vertices. -/
theorem polyhedra_numbers :
    (4 - (3 - 2) * (5 - 2) = (1 : ℤ) ∧ (12 : ℤ) - 30 + 20 = 2) ∧
    ((7 : ℕ).choose 2 = 21 ∧ (7 : ℤ) - 21 + 14 = 2 - 2 * 1 ∧ 3 * 14 = 2 * 21) ∧
    (∀ V E F₅ F₆ : ℚ, 2 * E = 5 * F₅ + 6 * F₆ → 3 * V = 2 * E → V - E + (F₅ + F₆) = 2 → F₅ = 12) ∧
    ∀ E F : ℚ, 10 - E + F = 2 - 2 * 2 → 3 * F = 2 * E → E = 36 ∧ F = 24 := by
  refine ⟨by norm_num, by norm_num [Nat.choose], fun V E F₅ F₆ h1 h2 h3 => by linarith,
    fun E F h1 h2 => ⟨by linarith, by linarith⟩⟩

/-- The worked example of Theorem 2.4: with `A = (0, 0)`, `B = (4, 0)`, `P = (2, 2)`, `Q = (0, 4)`
and `R = (0, 8)` the line `RP` is `y = 8 - 3x` and meets `AB` at `(8/3, 0)`, between `A` and `B`.
-/
theorem pasch_example :
    Sbtw ℝ ((4, 0) : ℝ × ℝ) (2, 2) (0, 4) ∧ Sbtw ℝ ((0, 0) : ℝ × ℝ) (0, 4) (0, 8) ∧
    ((0, 8) : ℝ × ℝ) ∈ eqLine 3 1 8 ∧ ((2, 2) : ℝ × ℝ) ∈ eqLine 3 1 8 ∧
    ((8 / 3, 0) : ℝ × ℝ) ∈ eqLine 3 1 8 ∧ Sbtw ℝ ((0, 0) : ℝ × ℝ) (8 / 3, 0) (4, 0) := by
  refine ⟨sbtw_coord.mpr ⟨by simp, 1 / 2, by norm_num, by norm_num, by ext <;> norm_num⟩,
    sbtw_coord.mpr ⟨by simp, 1 / 2, by norm_num, by norm_num, by ext <;> norm_num⟩,
    by norm_num [eqLine], by norm_num [eqLine], by norm_num [eqLine],
    sbtw_coord.mpr ⟨by simp, 2 / 3, by norm_num, by norm_num, by ext <;> norm_num⟩⟩

end Pasch
