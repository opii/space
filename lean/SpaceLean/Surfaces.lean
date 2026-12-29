import Mathlib

/-!
# Gluing surfaces and colouring maps (lessons `topological_gluing` and `map_coloring`)

A closed surface is a polygon whose sides are glued in pairs. The gluing is written as a word: one
letter for each pair of sides, read around the polygon, with a mark that says whether the side runs
along the boundary or against it (`a b a⁻¹ b⁻¹` is the torus).

* **Counting.** `vertices`, `edges` and `chi` compute, from the word alone, how many vertices and
  edges the glued surface has and its Euler characteristic `V - E + F` with `F = 1`; `orientable`
  says whether every letter comes once in each direction. The kernel evaluates them on the words
  of the lesson (`chi_torus`, `chi_klein`, …).
* **Gluing adds.** `gluing_counts` is the count behind `χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`,
  `connectedSum_genus` and `connectedSum_crosscaps` are the connected sums of closed surfaces, and
  `cover_chi` is the Euler characteristic of a cover with `d` sheets.
* **The Klein bottle in four dimensions.** `klein4` is constant on the classes of the gluing
  `(x, y) ∼ (x + 2π, -y) ∼ (x, y + 2π)`.
* **Colouring.** `edge_bound` is the bound `E ≤ 3V - 6` of a planar map, `exists_degree_le_five`
  the country with at most five neighbours, and `heawood` the number of Heawood with its defining
  property `heawood_spec`. `seven_colours` is the map of seven countries on the torus in which
  every country touches the six others.

The classification of closed surfaces, the invariance of the Euler characteristic and the theorems
on colourings are cited on the pages; they are not formalized here.
-/

open Real

namespace Surfaces

/-! ## A polygon with glued sides -/

/-- A side of the polygon: its letter, and `true` if it runs along the boundary. -/
abbrev Side := ℕ × Bool

/-- The letter `n`, along the boundary. -/
def s (n : ℕ) : Side := (n, true)

/-- The letter `n`, against the boundary (the inverse letter). -/
def s' (n : ℕ) : Side := (n, false)

/-- The side at the position `i` of a word. -/
def side (w : List Side) (i : ℕ) : Side := w.getD i (0, true)

/-- The vertex where the side at the position `i` starts, in the direction of its letter. Side `i`
of a polygon with `m` sides runs from the vertex `i` to the vertex `i + 1` (modulo `m`). -/
def tail (m i : ℕ) (d : Bool) : ℕ := if d then i else (i + 1) % m

/-- The vertex where the side at the position `i` ends, in the direction of its letter. -/
def head (m i : ℕ) (d : Bool) : ℕ := if d then (i + 1) % m else i

/-- The pairs of positions `i < j` with the same letter. -/
def pairs (w : List Side) : List (ℕ × ℕ) :=
  (List.range w.length).flatMap fun i =>
    ((List.range w.length).filter fun j => decide (i < j) && ((side w i).1 == (side w j).1)).map
      fun j => (i, j)

/-- Give every vertex that carries the label of `v` the label of `u`. -/
def union (lab : List ℕ) (u v : ℕ) : List ℕ :=
  lab.map fun x => if x = lab.getD v 0 then lab.getD u 0 else x

/-- The labels of the vertices after all the gluings: two vertices carry the same label exactly
when the gluing identifies them. -/
def glue (w : List Side) : List ℕ :=
  (pairs w).foldl
    (fun lab p =>
      union (union lab (tail w.length p.1 (side w p.1).2) (tail w.length p.2 (side w p.2).2))
        (head w.length p.1 (side w p.1).2) (head w.length p.2 (side w p.2).2))
    (List.range w.length)

/-- The number of vertices of the glued surface. -/
def vertices (w : List Side) : ℕ := ((List.range w.length).filter fun i => (glue w).contains i).length

/-- The number of its edges: one for each letter. -/
def edges (w : List Side) : ℕ := w.length / 2

/-- The Euler characteristic `V - E + F` of the glued surface, with one face. -/
def chi (w : List Side) : ℤ := (vertices w : ℤ) - edges w + 1

/-- The surface is orientable when every letter comes once in each direction. -/
def orientable (w : List Side) : Bool :=
  (pairs w).all fun p => (side w p.1).2 != (side w p.2).2

/-- The sphere `a a⁻¹`: two vertices, one edge. -/
theorem chi_sphere : vertices [s 0, s' 0] = 2 ∧ chi [s 0, s' 0] = 2 ∧ orientable [s 0, s' 0] = true := by
  decide

/-- The torus `a b a⁻¹ b⁻¹`: one vertex, two edges. -/
theorem chi_torus :
    vertices [s 0, s 1, s' 0, s' 1] = 1 ∧ chi [s 0, s 1, s' 0, s' 1] = 0
      ∧ orientable [s 0, s 1, s' 0, s' 1] = true := by
  decide

/-- The Klein bottle `a b a b⁻¹`. -/
theorem chi_klein :
    vertices [s 0, s 1, s 0, s' 1] = 1 ∧ chi [s 0, s 1, s 0, s' 1] = 0
      ∧ orientable [s 0, s 1, s 0, s' 1] = false := by
  decide

/-- The projective plane `a b a b`: two vertices. -/
theorem chi_projective :
    vertices [s 0, s 1, s 0, s 1] = 2 ∧ chi [s 0, s 1, s 0, s 1] = 1
      ∧ orientable [s 0, s 1, s 0, s 1] = false := by
  decide

/-- The surface of genus two `a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹`. -/
theorem chi_genus_two :
    chi [s 0, s 1, s' 0, s' 1, s 2, s 3, s' 2, s' 3] = -2
      ∧ orientable [s 0, s 1, s' 0, s' 1, s 2, s 3, s' 2, s' 3] = true := by
  decide

/-- The hexagon with opposite sides glued by translations, `a b c a⁻¹ b⁻¹ c⁻¹`, is a torus with
two vertices and three edges. -/
theorem chi_hexagon :
    vertices [s 0, s 1, s 2, s' 0, s' 1, s' 2] = 2 ∧ chi [s 0, s 1, s 2, s' 0, s' 1, s' 2] = 0
      ∧ orientable [s 0, s 1, s 2, s' 0, s' 1, s' 2] = true := by
  decide

/-- **Dyck's relation.** Three projective planes, `a a b b c c`, and a torus with one projective
plane, `a b a⁻¹ b⁻¹ c c`, have the same Euler characteristic `-1`, and neither is orientable. -/
theorem dyck :
    chi [s 0, s 0, s 1, s 1, s 2, s 2] = -1
      ∧ chi [s 0, s 1, s' 0, s' 1, s 2, s 2] = -1
      ∧ orientable [s 0, s 0, s 1, s 1, s 2, s 2] = false
      ∧ orientable [s 0, s 1, s' 0, s' 1, s 2, s 2] = false := by
  decide

/-! ## Gluing adds -/

/-- **The count behind `χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`.** If the cells of `A ∩ B` are counted
once in the union, the alternating sums add. -/
theorem gluing_counts (V₁ E₁ F₁ V₂ E₂ F₂ V₀ E₀ F₀ : ℤ) :
    (V₁ + V₂ - V₀) - (E₁ + E₂ - E₀) + (F₁ + F₂ - F₀)
      = (V₁ - E₁ + F₁) + (V₂ - E₂ + F₂) - (V₀ - E₀ + F₀) := by
  ring

/-- The connected sum of the orientable surfaces of genus `g₁` and `g₂` has the genus `g₁ + g₂`:
the two discs that are removed cost `2`, the circle of the gluing costs nothing. -/
theorem connectedSum_genus (g₁ g₂ : ℤ) :
    ((2 - 2 * g₁) - 1) + ((2 - 2 * g₂) - 1) - 0 = 2 - 2 * (g₁ + g₂) := by
  ring

/-- The same for sums of `k₁` and `k₂` projective planes. -/
theorem connectedSum_crosscaps (k₁ k₂ : ℤ) :
    ((2 - k₁) - 1) + ((2 - k₂) - 1) - 0 = 2 - (k₁ + k₂) := by
  ring

/-- A cover with `d` sheets has `d` cells over every cell. -/
theorem cover_chi (d V E F : ℤ) : d * V - d * E + d * F = d * (V - E + F) := by
  ring

/-- The orientable double cover of a sum of `k` projective planes has the genus `k - 1`. -/
theorem double_cover_genus (k : ℤ) : 2 * (2 - k) = 2 - 2 * (k - 1) := by
  ring

/-! ## The Klein bottle in four dimensions -/

/-- A map of the plane to `ℝ⁴`: a torus in the first two coordinates, a half-twist in the last
two. -/
noncomputable def klein4 (x y : ℝ) : Fin 4 → ℝ :=
  ![(2 + cos y) * cos x, (2 + cos y) * sin x, sin y * cos (x / 2), sin y * sin (x / 2)]

/-- It does not change when `x` grows by `2π` and `y` changes its sign: the gluing of the Klein
bottle. -/
theorem klein4_glue (x y : ℝ) : klein4 (x + 2 * π) (-y) = klein4 x y := by
  have h : (x + 2 * π) / 2 = x / 2 + π := by ring
  simp only [klein4, h, cos_neg, sin_neg, cos_add_two_pi, sin_add_two_pi, cos_add_pi, sin_add_pi]
  ext i
  fin_cases i <;> simp

/-- It has the period `2π` in `y`. -/
theorem klein4_period (x y : ℝ) : klein4 x (y + 2 * π) = klein4 x y := by
  simp only [klein4, cos_add_two_pi, sin_add_two_pi]

/-! ## Colouring maps -/

/-- **A planar map has few edges.** From Euler's formula `V - E + F = 2` and three or more sides
on every face, `3F ≤ 2E`. -/
theorem edge_bound {V E F : ℤ} (euler : V - E + F = 2)
    (faces : 3 * F ≤ 2 * E) : E ≤ 3 * V - 6 := by
  omega

/-- On a surface with the Euler characteristic `χ` the same count gives `E ≤ 3V - 3χ`. The
hypothesis is `χ ≤ V - E + F`: equality holds when every face is a disc, and faces that are not
discs only make the count larger. -/
theorem edge_bound_surface {V E F χ : ℤ} (euler : χ ≤ V - E + F)
    (faces : 3 * F ≤ 2 * E) :
    E ≤ 3 * V - 3 * χ := by
  omega

/-- **A country with at most five neighbours.** A finite graph with `2E ≤ 6V - 12` has a vertex of
degree at most five. -/
theorem exists_degree_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (h : 2 * G.edgeFinset.card + 12 ≤ 6 * Fintype.card V) :
    ∃ v, G.degree v ≤ 5 := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hge : ∑ _v : V, 6 ≤ ∑ v, G.degree v := Finset.sum_le_sum fun v _ => hcon v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
  omega

/-- The complete graph on five vertices has too many edges for the plane: `10 > 3·5 - 6`. -/
theorem k5_count : ¬ ((10 : ℤ) ≤ 3 * 5 - 6) := by norm_num

/-- **Heawood's number** of a surface with the Euler characteristic `χ = 2 - ε`:
`⌊(7 + √(1 + 24ε))/2⌋ = ⌊(7 + √(49 - 24χ))/2⌋`. -/
def heawood (ε : ℕ) : ℕ := (7 + Nat.sqrt (1 + 24 * ε)) / 2

/-- The sphere, the projective plane, the torus and the Klein bottle, the surfaces with
`χ = -1, …, -6`. -/
theorem heawood_table :
    [heawood 0, heawood 1, heawood 2, heawood 3,
      heawood 4, heawood 5, heawood 6, heawood 7,
      heawood 8] = [4, 6, 7, 7, 8, 9, 9, 10, 10] := by
  norm_num [heawood]

/-- **What the number means.** For `n ≥ 3`, `n` countries that all touch one another pass the
edge count `n(n - 1)/2 ≤ 3n - 3χ` on a surface with `χ = 2 - ε` exactly when `n ≤ heawood ε`. -/
theorem heawood_spec (ε n : ℕ) (hn : 3 ≤ n) :
    n ≤ heawood ε ↔ n * n + 12 ≤ 7 * n + 6 * ε := by
  unfold heawood
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  rcases Nat.lt_or_ge n 4 with h3 | h4
  · obtain rfl : n = 3 := by omega
    constructor
    · intro _
      omega
    · intro _
      omega
  have key : 2 * n - 7 ≤ Nat.sqrt (1 + 24 * ε) ↔ (2 * n - 7) * (2 * n - 7) ≤ 1 + 24 * ε :=
    Nat.le_sqrt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h1 : 2 * (k + 4) - 7 = 2 * k + 1 := by omega
  rw [h1] at key
  constructor
  · intro h
    have h2 : 2 * k + 1 ≤ Nat.sqrt (1 + 24 * ε) := by omega
    have h3 := key.1 h2
    nlinarith
  · intro h
    have h3 : (2 * k + 1) * (2 * k + 1) ≤ 1 + 24 * ε := by nlinarith
    have h2 := key.2 h3
    omega

/-! ## Seven colours on the torus -/

/-- The colour of the hexagon with the axial coordinates `(a, b)`. -/
def hexColour (a b : ℤ) : ℤ := (a + 3 * b) % 7

/-- **Seven countries that all touch.** A hexagon and its six neighbours have seven different
colours: every country of the map touches the six others. -/
theorem seven_colours (a b : ℤ) :
    (([(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
        : List (ℤ × ℤ)).map
      fun d => hexColour (a + d.1) (b + d.2)).Nodup := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, hexColour, or_false, not_or, and_true, not_false_eq_true]
  omega

/-- The colouring has the periods `(3, -1)` and `(1, 2)`: it lives on the torus that is the plane
modulo these two translations, a torus of seven hexagons. -/
theorem seven_colours_periods (a b : ℤ) :
    hexColour (a + 3) (b - 1) = hexColour a b ∧
    hexColour (a + 1) (b + 2) = hexColour a b := by
  unfold hexColour
  omega

/-- The map has `7` countries, `7·6/2 = 21` borders and `7·6/3 = 14` corners: `χ = 0`, and it
meets the edge bound `E ≤ 3V - 3χ` of its dual graph `K₇` with equality, `21 = 3·7`. -/
theorem seven_colours_count : (14 : ℤ) - 21 + 7 = 0 ∧ (21 : ℤ) = 3 * 7 - 3 * 0 := by norm_num

end Surfaces
