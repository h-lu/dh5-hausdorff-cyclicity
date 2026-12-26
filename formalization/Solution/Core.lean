module

public import Solution.LineFloor

/-! ### The rescaled lower graph and its differential equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

structure Data where
  p : ℝ
  b : ℝ
  a : ℝ
  H : ℝ
  f : ℝ
  B : ℝ
  C : ℝ

def data (p : Params) (c : ℝ) : Data :=
  let u := unit p c
  ⟨A p c,-d p c/u,j p c/u^2,h p c/u^3,f p c,B p c*u,C p c*u^2⟩

def V (s : Data) (t z : ℝ) := s.p*t^2-s.b*t+s.a+z*(s.f+s.B*t+s.C*z)
def N (s : Data) (t z : ℝ) := t*z+s.H
def Vt (s : Data) (t z : ℝ) := 2*s.p*t-s.b+s.B*z
def Vz (s : Data) (t z : ℝ) := s.f+s.B*t+2*s.C*z
def Dv (s : Data) (t z : ℝ) := Vt s t z+t
def F (s : Data) (t z : ℝ) := N s t z/V s t z
def graph (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) :=
  bottom p c Γ (unit p c*t)/unit p c^2
def point (p : Params) (c t z : ℝ) := lift p c (unit p c*t,unit p c^2*z)

structure At (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) : Prop where
  scale : Scale p c (unit p c)
  mark : marked (normalField p) 0 Γ
  span : Within p c Γ (unit p c*t)

variable {p : Params} {c t r : ℝ} {Γ : Orbit}

theorem vx (e : Scale p c (unit p c)) (z : Point) (hx : x p c z = unit p c*t) :
    dx p c z = unit p c^2 * V (data p c) t (y p c z/unit p c^2) := by
  rw [dx_eq e.root.2.2.2.2.ne' e.root.1,hx]
  dsimp [V,data]
  have := e.pos
  field_simp
  ring

theorem vy (e : Scale p c (unit p c)) (z : Point) (hx : x p c z = unit p c*t) :
    dy p c z = unit p c^3 * N (data p c) t (y p c z/unit p c^2) := by
  rw [dy_eq e.root.2.2.2.2.ne',e.root.1,hx]
  dsimp [N,data]
  have := e.pos
  field_simp
  ring

namespace At
variable (e : At p c Γ t)
include e

theorem low_eq : low p c Γ (unit p c*t) ∈ Γ ∧ x p c (low p c Γ (unit p c*t)) =
    unit p c*t ∧ 0 < dx p c (low p c Γ (unit p c*t)) :=
  lower e.scale.root e.mark e.span

theorem height : unit p c^2*graph p c Γ t = y p c (low p c Γ (unit p c*t)) :=
  mul_div_cancel₀ _ (pow_ne_zero 2 e.scale.pos.ne')

theorem hit : point p c t (graph p c Γ t) ∈ Γ := by
  rw [point,e.height]
  rw [show y p c (low p c Γ (unit p c*t)) = bottom p c Γ (unit p c*t) from rfl,
    bottom_hit e.scale.root e.mark e.span]
  exact e.low_eq.1

theorem pos : 0 < graph p c Γ t :=
  div_pos (barrier e.mark e.scale.root.2.2.2.2.ne' (Or.inl e.scale.root.1) e.low_eq.1)
    (pow_pos e.scale.pos _)

theorem speed : 0 < V (data p c) t (graph p c Γ t) := by
  have hh := e.low_eq.2.2
  rw [vx e.scale _ e.low_eq.2.1] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem ode : HasDerivAt (graph p c Γ) (F (data p c) t (graph p c Γ t)) t := by
  have hd := bottom_deriv e.scale.root e.mark e.span
  rw [vx e.scale _ e.low_eq.2.1,vy e.scale _ e.low_eq.2.1] at hd
  convert! (hd.comp t ((hasDerivAt_id' t).const_mul (unit p c))).div_const (unit p c^2) using 1
  dsimp [F,graph,bottom]
  have := e.scale.pos
  field_simp

theorem plane {z : Point} (hz : z ∈ Γ) (hx : x p c z = unit p c*r) :
    graph p c Γ t + F (data p c) t (graph p c Γ t)*(r-t) ≤ y p c z/unit p c^2 := by
  have hh := support e.scale.root e.mark e.low_eq.1 (Or.inl hz)
  rw [vx e.scale _ e.low_eq.2.1,vy e.scale _ e.low_eq.2.1,hx,e.low_eq.2.1] at hh
  change unit p c^3*N (data p c) t (graph p c Γ t)*_ ≤
    unit p c^2*V (data p c) t (graph p c Γ t)*(y p c z-_) at hh
  rw [← e.height] at hh
  have := e.scale.pos
  have := e.speed
  unfold F
  field_simp
  apply le_of_mul_le_mul_left _ (pow_pos e.scale.pos 2)
  linarith only [hh]

theorem tangent (hr : At p c Γ r) :
    graph p c Γ t + F (data p c) t (graph p c Γ t)*(r-t) ≤ graph p c Γ r :=
  e.plane hr.low_eq.1 hr.low_eq.2.1

end At

end DH5.Line.Core
end
