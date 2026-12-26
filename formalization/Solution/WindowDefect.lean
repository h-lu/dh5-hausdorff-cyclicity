module

public import Solution.WindowLine

/-! ### The line acquired in the original coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

namespace Adapted
variable {X : Phys} {P : Model} {B : Axes} {w : ℝ*} {q : ℝ}
    (e : Adapted X P B w q)
include e
variable {r d x y : ℝ*}

omit e in
def n (P : Model) (B : Axes) (r x y : ℝ*) := P.n r (B.r x y) (B.t x y)

omit e in
def z (P : Model) (B : Axes) (r : ℝ*) := B.slope (P.k r)

omit e in
theorem linear (r x y : ℝ*) : n P B r x y = n P B r 1 0*x+n P B r 0 1*y := by
  dsimp [n,Model.n,Axes.r,Axes.t]; ring

theorem vertical (hr : Lim r (1-q)) : Lim (n P B r 0 1) 1 := by
  have h := e.rows _ _ Lim.zero Lim.one
  simpa using! ((e.model.D hr).div (e.model.M hr.bdd) one_ne_zero).mul
    (h.2.sub (hr.mul h.1))

theorem horiz (hr : Lim r (1-q)) : Lim (z P B r) 0 := e.slope (e.model.k hr.bdd)

theorem project_lin (r x y : ℝ*) :
    n P B r (X.lin x y) (X.aux x y) =
    w * P.n r (B.r x y-P.e*B.t x y) (B.r x y+B.t x y) := by
  rw [n,e.rx,e.ty,Model.n,Model.n]; ring

theorem project_quad (r x y : ℝ*) :
    n P B r (X.first x y) (X.second x y) =
    w * P.n r (P.F (B.r x y) (B.t x y)) (P.J (B.r x y) (B.t x y)) := by
  rw [n,e.fx,e.jy,Model.n,Model.n]; ring

theorem null (hr : Lim r (1-q)) :
    n P B r (X.lin 1 (z P B r)) (X.aux 1 (z P B r)) = 0 := by
  rw [e.project_lin,z,e.model.vanish hr.bdd (e.slope_val (e.model.k hr.bdd)).1,mul_zero]

theorem error (hr : Lim r (1-q)) (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r))
    (hx : Bdd x) (hy : Bdd y) :
    Tiny d (n P B r (X.first x y) (X.second x y)-
      n P B r (X.lin x y) (X.aux x y)*n P B r x y) := by
  have h := e.rows x y hx.choose_spec hy.choose_spec
  rw [e.project_quad,e.project_lin,mul_assoc,← mul_sub]
  exact (e.model.error hr hg hl h.1.bdd h.2.bdd).left e.time.bdd

theorem line_error (hr : Lim r (1-q)) (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r))
    (hx : Bdd x) (hy : Bdd y) :
    Tiny d (X.cross (z P B r) (X.first x y) (X.second x y)-
      X.cross (z P B r) (X.lin x y) (X.aux x y)*n P B r x y) := by
  have hv := e.vertical hr
  have hw := e.horiz hr
  have hm := (e.phys.a.mul Lim.one).add (e.phys.b.mul hw)
  have H (u v : ℝ*) : X.cross (z P B r) u v =
      X.lin 1 (z P B r) * n P B r u v / n P B r 0 1 := by
    rw [eq_div_iff (hv.ne one_ne_zero),Phys.cross,linear r u v]
    have h := e.null hr
    rw [linear] at h
    linear_combination -u*h
  rw [H,H,div_mul_eq_mul_div,← sub_div,mul_assoc,← mul_sub]
  exact ((e.error hr hg hl hx hy).left hm.bdd).div hv one_ne_zero

theorem cubic_error (hr : Lim r (1-q)) (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r)) :
    Tiny d (X.C.ev (z P B r)) := by
  have h := e.line_error hr hg hl Lim.one.bdd (e.horiz hr).bdd
  rw [Phys.cross,Phys.cross,show X.lin 1 (z P B r)*X.aux 1 (z P B r)-
    X.aux 1 (z P B r)*X.lin 1 (z P B r) = 0 by ring,zero_mul,sub_zero,← X.hom] at h
  exact h
end Adapted

end DH5.Window
end
