module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Planar fields of degree at most two (§§1–2)
Twelve unrestricted real coefficients include affine and constant fields.
-/

namespace FourCycles

abbrev Plane := ℝ × ℝ

structure Poly where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  x : ℝ
  y : ℝ
  c : ℝ

def Poly.eval (p : Poly) (z : Plane) : ℝ :=
  p.xx * z.1^2 + p.xy * z.1 * z.2 + p.yy * z.2^2 + p.x * z.1 + p.y * z.2 + p.c

def Poly.dx (p : Poly) (z : Plane) : ℝ := 2 * p.xx * z.1 + p.xy * z.2 + p.x

def Poly.dy (p : Poly) (z : Plane) : ℝ := p.xy * z.1 + 2 * p.yy * z.2 + p.y

def Poly.quad (p : Poly) : Poly := { p with x := 0, y := 0, c := 0 }

structure Field where
  X : Poly
  Y : Poly

def Field.eval (F : Field) (z : Plane) : Plane := (F.X.eval z, F.Y.eval z)

def Field.quad (F : Field) : Field := ⟨F.X.quad, F.Y.quad⟩

def Field.det (F : Field) (z : Plane) : ℝ :=
  F.X.dx z * F.Y.dy z - F.X.dy z * F.Y.dx z

def Field.trace (F : Field) (z : Plane) : ℝ := F.X.dx z + F.Y.dy z

def Field.H (F : Field) (z : Plane) : ℝ := F.quad.det z

def Field.T (F : Field) (z : Plane) : ℝ :=
  z.1 * F.quad.Y.eval z - z.2 * F.quad.X.eval z

def Field.positiveDefinite (F : Field) : Prop := ∀ z : Plane, z ≠ 0 → 0 < F.H z

/-- Equilibria whose linearization has nonreal eigenvalues. -/
def Field.good (F : Field) : Set Plane := {z | F.eval z = 0 ∧ F.trace z ^ 2 < 4 * F.det z}

end FourCycles
