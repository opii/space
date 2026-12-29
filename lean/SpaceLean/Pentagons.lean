import Mathlib

/-!
# Exactly twelve pentagons (lessons `mapping_sphere_s2` and `discrete_geometry`)

A closed polyhedron of Euler characteristic `2` whose faces are `p` pentagons and `h` hexagons, with
three faces at every corner, has exactly `12` pentagons, however many hexagons it has. This is why
the H3 grid on the globe, a soccer ball and the C₆₀ molecule all have twelve pentagons.
-/

/-- The twelve-pentagon theorem: pure counting, checked by the `omega` decision procedure. -/
theorem twelve_pentagons (V E F p h : ℕ)
    (euler : V + F = E + 2)          -- V - E + F = 2
    (faces : F = p + h)               -- every face is a pentagon or a hexagon
    (edges : 2 * E = 5 * p + 6 * h)   -- every edge borders two faces
    (corners : 3 * V = 2 * E) :       -- three edges meet at every corner
    p = 12 := by
  omega

/-- The soccer ball: `12` pentagons and `20` hexagons give `60` corners and `90` edges. -/
example :
    60 + (12 + 20) = 90 + 2 ∧ 2 * 90 = 5 * 12 + 6 * 20 ∧ 3 * 60 = 2 * 90 := by
  decide
