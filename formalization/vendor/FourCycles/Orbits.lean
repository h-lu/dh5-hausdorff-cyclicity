module

public import FourCycles.Field
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Cycles and local forward returns (§§1–2)

Time is real. We count images of trajectories, so time shifts, changes of starting
point and repetitions of a period do not give extra cycles. Counts use the extended
naturals, in which an infinite set has cardinality ⊤.
-/

namespace FourCycles

open Set Filter
open scoped Topology

abbrev Orbit := Set Plane

/-- The differential equation for the actual quadratic vector field. -/
def Field.Solution (F : Field) (z : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt z (F.eval (z t)) t

def Field.PeriodicOrbit (F : Field) (Γ : Orbit) : Prop :=
  ∃ z : ℝ → Plane, F.Solution z ∧ (∃ s t, z s ≠ z t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧ range z = Γ

/-- Isolation in an open neighborhood of the entire orbit. -/
def Field.cycles (F : Field) : Set Orbit :=
  {Γ | F.PeriodicOrbit Γ ∧ ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧
    ∀ Γ', F.PeriodicOrbit Γ' → Γ' ⊆ U → Γ' = Γ}

/-- The point belongs to a bounded component of the complement. -/
def Surrounds (Γ : Orbit) (a : Plane) : Prop :=
  a ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ a)

def Field.nest (F : Field) (a : Plane) : Set Orbit :=
  {Γ | Γ ∈ F.cycles ∧ F.eval a = 0 ∧ Surrounds Γ a}

def Field.marks (F : Field) : Set Plane := {a | (F.nest a).Nonempty}

def Field.attractingFocus (F : Field) (a : Plane) : Prop :=
  a ∈ F.good ∧ F.trace a < 0

def wedge (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- First positive return to a section. Only the finite trajectory segment is required
to solve the ODE. There is no completeness assumption on the field off the cycle. -/
def Field.FirstHit (F : Field) (S : Set Plane) (a b : Plane) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ z : ℝ → Plane, z 0 = a ∧ z T = b ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t) ∧ ∀ t ∈ Ioo 0 T, z t ∉ S

/-- A germ of a C³ forward Poincaré return on a transverse arc. -/
structure ReturnAt (F : Field) (Γ : Orbit) (P : ℝ → ℝ) (r : ℝ) : Prop where
  periodic : F.PeriodicOrbit Γ
  fixed : P r = r
  smooth : ContDiffAt ℝ 3 P r
  chart : ∃ (σ : ℝ → Plane) (l u : ℝ), r ∈ Ioo l u ∧ σ r ∈ Γ ∧
    ContDiffOn ℝ 3 σ (Ioo l u) ∧ InjOn σ (Ioo l u) ∧
    wedge (deriv σ r) (F.eval (σ r)) ≠ 0 ∧
    ∀ᶠ x in 𝓝 r, P x ∈ Ioo l u ∧ F.FirstHit (σ '' Ioo l u) (σ x) (σ (P x))

def Field.hyperbolic (F : Field) (Γ : Orbit) : Prop :=
  ∃ P r, ReturnAt F Γ P r ∧ deriv P r ≠ 1

def upperHalfPlane : Set Plane := {z | 0 < z.2}

/-- The conditions on the return germ in (16.1). -/
structure Contact (P : ℝ → ℝ) (r : ℝ) : Prop where
  fixed : P r = r
  tangent : deriv P r = 1
  flat : iteratedDeriv 2 P r = 0

/-- The geometric conclusion in Lemma 2.1 used by the counting argument.
It concerns **all** enclosed equilibria, including potentially degenerate ones. -/
def DiskMarks (F : Field) : Prop :=
  ∀ Γ ∈ F.cycles, ∃ a ∈ F.good, Surrounds Γ a ∧
    ∀ b, F.eval b = 0 → Surrounds Γ b → b = a

/-- The two claims of Proposition 11.14. -/
structure Distribution (F : Field) : Prop where
  singleton : ∀ a ∈ F.marks, ∀ b ∈ F.marks, a ≠ b →
    (F.nest a).encard = 1 ∨ (F.nest b).encard = 1
  both : ¬ F.positiveDefinite → ∀ a ∈ F.marks, ∀ b ∈ F.marks, a ≠ b →
    (F.nest a).encard = 1

/-- The equality case states which nests are occupied and partitions all cycles. -/
def ThreeOne (F : Field) : Prop :=
  ∃ a b, a ≠ b ∧ F.marks = {a, b} ∧ Disjoint (F.nest a) (F.nest b) ∧
    F.cycles = F.nest a ∪ F.nest b ∧
    (F.nest a).encard = 3 ∧ (F.nest b).encard = 1

def NestBound (F : Field) : Prop := ∀ a, (F.nest a).encard ≤ 3

/-- Theorem 1.1(i)–(ii) as a proposition about the original coefficients and ODE. -/
def ProposedBound : Prop :=
  ∀ F : Field, NestBound F ∧ F.cycles.encard ≤ 4 ∧
    (F.cycles.encard = 4 → ThreeOne F)

/-- The supplementary existence claim, separate from the upper bound. -/
def Attainment : Prop := ∃ F : Field, 4 ≤ F.cycles.encard

end FourCycles
