import Mathlib

/-!
# Which concept is built on which?

For every concept in `concepts`, walk through the constants used in its definition (its type and its
value; for a structure or class, the types of its fields; for a theorem used along the way, only its
statement, never its proof), and stop at the first other concept met on each path. Output:

* `A -> B`: the definition of `A` uses `B`;
* `T :: A, B, …`: the statement of the bridge theorem `T` mentions the concepts `A`, `B`, ….

`figures/49_concept_graph.py` removes the edges implied by longer paths and draws the figures.

Run from `lean/`:  lake env lean scripts/ConceptGraph.lean > ../figures/data/49_concept_edges.txt
-/

open Lean

/-- Constants that the declaration `n` mentions, except inside proofs. -/
def usedConstants (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo t) => t.type.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.inductInfo i) => i.ctors.foldl (init := i.type.getUsedConstants) fun acc c =>
      match env.find? c with
      | some cc => acc ++ cc.type.getUsedConstants
      | none => acc
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The concepts reached from the constants `start` without passing through another concept. -/
def reach (env : Environment) (concepts : NameSet) (self : Name) (start : Array Name) :
    Array Name × Nat := Id.run do
  let mut stack := start
  let mut seen : NameSet := NameSet.empty.insert self
  let mut found : Array Name := #[]
  let mut steps := 0
  while !stack.isEmpty && steps < 3000000 do
    steps := steps + 1
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if concepts.contains n then
      found := found.push n
    else
      stack := stack ++ usedConstants env n
  return (found, steps)

def concepts : List Name := [
  ``Real, ``Complex, ``tsum, ``MetricSpace, ``NormedAddCommGroup, ``InnerProductSpace,
  ``ChartedSpace, ``IsManifold, ``TangentSpace, ``Bundle.RiemannianMetric, ``IsRiemannianManifold,
  ``CovariantDerivative, ``CovariantDerivative.IsLeviCivitaConnection, ``VectorField.mlieBracket,
  ``NormedSpace.exp, ``Complex.exp, ``Real.exp, ``Real.cos, ``Real.pi, ``Quaternion, ``Matrix,
  ``circleIntegral, ``MeromorphicAt, ``riemannZeta, ``UpperHalfPlane, ``Projectivization,
  ``InformationTheory.klDiv, ``MeasureTheory.Measure, ``MeasureTheory.integral, ``fderiv]

def bridges : List Name := [
  ``Complex.exp_eq_exp_ℂ, ``Quaternion.exp_of_re_eq_zero, ``Matrix.exp_diagonal, ``riemannZeta_two,
  ``circleIntegral.integral_sub_inv_of_mem_ball]

#eval show CoreM Unit from do
  let env ← getEnv
  let set := concepts.foldl (fun s n => s.insert n) NameSet.empty
  for c in concepts do
    let (found, steps) := reach env set c (usedConstants env c)
    IO.println s!"# {c}: {steps} steps"
    for d in found do
      IO.println s!"{c} -> {d}"
  for t in bridges do
    let some ci := env.find? t | IO.println s!"# MISSING {t}"
    let (found, _) := reach env set t ci.type.getUsedConstants
    IO.println s!"{t} :: {", ".intercalate (found.toList.map toString)}"
