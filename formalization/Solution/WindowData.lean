module

public import Solution.WindowCubic

/-! ### The linear and quadratic parts and their rotation invariant -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

structure Phys where
  a : ℝ*
  b : ℝ*
  c : ℝ*
  d : ℝ*
  p : ℝ*
  q : ℝ*
  r : ℝ*
  s : ℝ*
  t : ℝ*
  u : ℝ*

namespace Phys
variable (X : Phys) (x y U V : ℝ*)

def lin := X.a*x+X.b*y
def aux := X.c*x+X.d*y
def first := X.p*x^2+X.q*x*y+X.r*y^2
def second := X.s*x^2+X.t*x*y+X.u*y^2
def dx := 2*X.p+X.t
def dy := X.q+2*X.u
def rot : Phys :=
  ⟨U*X.a-V*X.c,U*X.b-V*X.d,V*X.a+U*X.c,V*X.b+U*X.d,
   U*X.p-V*X.s,U*X.q-V*X.t,U*X.r-V*X.u,V*X.p+U*X.s,V*X.q+U*X.t,V*X.r+U*X.u⟩
def det := X.a*X.d-X.b*X.c
def cross (z a b : ℝ*) := X.lin 1 z*b-X.aux 1 z*a
def C : Cub := ⟨X.a*X.s-X.c*X.p,X.b*X.s+X.a*X.t-X.d*X.p-X.c*X.q,
  X.b*X.t+X.a*X.u-X.d*X.q-X.c*X.r,X.b*X.u-X.d*X.r⟩

theorem hom : X.C.hom x y = X.lin x y*X.second x y-X.aux x y*X.first x y := by
  unfold Cub.hom C lin aux first second; dsimp; ring

theorem rotate_cross (z : ℝ*) (h : U^2+V^2 = 1) :
    (X.rot U V).cross z ((X.rot U V).first x y) ((X.rot U V).second x y) =
      X.cross z (X.first x y) (X.second x y) := by
  dsimp [cross,lin,aux,first,second,rot]
  linear_combination ((X.a*1+X.b*z)*(X.s*x^2+X.t*x*y+X.u*y^2)-
    (X.c*1+X.d*z)*(X.p*x^2+X.q*x*y+X.r*y^2))*h

theorem rotate_lin (z : ℝ*) (h : U^2+V^2 = 1) :
    (X.rot U V).cross z ((X.rot U V).lin x y) ((X.rot U V).aux x y) =
      X.det*(y-z*x) := by
  dsimp [cross,lin,aux,rot,det]
  linear_combination (X.a*X.d-X.b*X.c)*(y-z*x)*h

theorem rotate_hom (h : U^2+V^2 = 1) :
    (X.rot U V).C.hom x y = X.C.hom x y := by
  rw [hom,hom]
  dsimp [lin,aux,first,second,rot]
  linear_combination ((X.a*x+X.b*y)*(X.s*x^2+X.t*x*y+X.u*y^2)-
    (X.c*x+X.d*y)*(X.p*x^2+X.q*x*y+X.r*y^2))*h

structure Close (Y : Phys) : Prop where
  a : Lim Y.a 1
  b : Lim Y.b 0
  c : Lim Y.c 0
  d : Lim Y.d 1
  p : Lim Y.p 0
  q : Lim Y.q 1
  r : Lim Y.r 0
  s : Lim Y.s 0
  t : Lim Y.t 0
  u : Lim Y.u 1

variable {X U V x y}

theorem Close.rot (h : X.Close) (hu : Lim U 1) (hv : Lim V 0) : (X.rot U V).Close := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Phys.rot] using (hu.mul h.a).sub (hv.mul h.c)
  · simpa [Phys.rot] using (hu.mul h.b).sub (hv.mul h.d)
  · simpa [Phys.rot] using (hv.mul h.a).add (hu.mul h.c)
  · simpa [Phys.rot] using (hv.mul h.b).add (hu.mul h.d)
  · simpa [Phys.rot] using (hu.mul h.p).sub (hv.mul h.s)
  · simpa [Phys.rot] using (hu.mul h.q).sub (hv.mul h.t)
  · simpa [Phys.rot] using (hu.mul h.r).sub (hv.mul h.u)
  · simpa [Phys.rot] using (hv.mul h.p).add (hu.mul h.s)
  · simpa [Phys.rot] using (hv.mul h.q).add (hu.mul h.t)
  simpa [Phys.rot] using (hv.mul h.r).add (hu.mul h.u)

theorem Close.det (h : X.Close) : Lim X.det 1 := by
  simpa [Phys.det] using (h.a.mul h.d).sub (h.b.mul h.c)

end Phys

end DH5.Window
end
