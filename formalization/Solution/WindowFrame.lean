module

public import Solution.WindowData

/-! ### Equations of the inverse linear change of basis -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

/-- Normalized parameters, with e the square of the spectral ratio. -/
structure Model where
  e : ℝ*
  a : ℝ*
  b : ℝ*
  c : ℝ*
  d : ℝ*

namespace Model
variable (P : Model) (x y : ℝ*)
def F := x*y-P.d*y^2
def J := P.a*x^2+P.b*x*y+(1+P.c)*y^2
def M := 1+P.e*x^2
def P₁ := x-P.d*x^2
def G := P.a+P.b*x+P.c*x^2+P.d*x^3
def D := P.b+(1+2*P.c)*x+2*P.d*x^2
def E := 1+P.c+P.d*x
def L := P.E x*P.M x-(1+P.e*x)*P.D x
def h := P.L x/P.D x
def H : Cub := ⟨-P.a,1-P.b+P.e*P.a,P.e*P.b-P.d-P.c,P.e-P.d+P.e*P.c⟩

theorem hom : P.H.hom x y = (x+y)*P.F x y-(x-P.e*y)*P.J x y := by
  dsimp [Cub.hom,H,F,J]; ring

structure Close (P : Model) (q : ℝ) : Prop where
  e : Lim P.e 0
  pos : 0 < P.e
  a : Lim P.a 0
  b : Lim P.b q
  c : Lim P.c 0
  d : Lim P.d 0
end Model

structure Axes where
  i : ℝ*
  j : ℝ*
  k : ℝ*
  l : ℝ*

def Axes.r (B : Axes) (x y : ℝ*) := B.i*x+B.j*y
def Axes.t (B : Axes) (x y : ℝ*) := B.k*x+B.l*y
def Axes.det (B : Axes) := B.i*B.l-B.j*B.k

structure Frame (X : Phys) (P : Model) (B : Axes) (w : ℝ*) : Prop where
  ne : B.det ≠ 0
  rx : ∀ x y, B.r (X.lin x y) (X.aux x y) = w*(B.r x y-P.e*B.t x y)
  ty : ∀ x y, B.t (X.lin x y) (X.aux x y) = w*(B.r x y+B.t x y)
  fx : ∀ x y, B.r (X.first x y) (X.second x y) = w*P.F (B.r x y) (B.t x y)
  jy : ∀ x y, B.t (X.first x y) (X.second x y) = w*P.J (B.r x y) (B.t x y)

namespace Frame
variable {X : Phys} {P : Model} {B : Axes} {w : ℝ*} (e : Frame X P B w)
include e

theorem form (x y : ℝ*) : B.det*X.C.hom x y = -w^2*P.H.hom (B.r x y) (B.t x y) := by
  rw [X.hom,P.hom]
  have h (u v s t : ℝ*) : B.det*(u*t-v*s) = B.r u v*B.t s t-B.t u v*B.r s t := by
    unfold Axes.det Axes.r Axes.t; ring
  rw [h,e.rx,e.ty,e.fx,e.jy]
  ring

theorem trace :
    X.dx = w*(P.b*B.i+(3+2*P.c)*B.k) ∧ X.dy = w*(P.b*B.j+(3+2*P.c)*B.l) := by
  have h₁ := e.fx 1 0
  have h₂ := e.fx 0 1
  have h₃ := e.fx 1 1
  have h₄ := e.jy 1 0
  have h₅ := e.jy 0 1
  have h₆ := e.jy 1 1
  dsimp [Axes.r,Axes.t,Phys.first,Phys.second,Model.F,Model.J] at *
  constructor
  · apply mul_left_cancel₀ e.ne
    unfold Axes.det Phys.dx
    linear_combination (2*B.l+B.k)*h₁+B.k*h₂-B.k*h₃-(2*B.j+B.i)*h₄-B.i*h₅+B.i*h₆
  apply mul_left_cancel₀ e.ne
  unfold Axes.det Phys.dy
  linear_combination B.l*(h₃-h₁-h₂)-2*B.k*h₂-B.j*(h₆-h₄-h₅)+2*B.i*h₅
end Frame

end DH5.Window
end
