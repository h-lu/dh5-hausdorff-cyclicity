module

public import Solution.PathPole

/-! ### A nonzero cubic for the first normalization axis -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

structure Defined (t : ℕ → ℝ) (X : Phys) : Prop where
  a : X.a ∈ fieldOf t
  b : X.b ∈ fieldOf t
  c : X.c ∈ fieldOf t
  d : X.d ∈ fieldOf t
  p : X.p ∈ fieldOf t
  q : X.q ∈ fieldOf t
  r : X.r ∈ fieldOf t
  s : X.s ∈ fieldOf t
  t' : X.t ∈ fieldOf t
  u : X.u ∈ fieldOf t

def axis (X : Phys) (w : ℝ*) : Cub :=
  ⟨X.c*X.p+(X.d-w)*X.s,X.c*X.q+(X.d-w)*X.t-((X.a-w)*X.p+X.b*X.s),
    X.c*X.r+(X.d-w)*X.u-((X.a-w)*X.q+X.b*X.t),-((X.a-w)*X.r+X.b*X.u)⟩

theorem axis_form (X : Phys) (w x y : ℝ*) :
    (axis X w).hom x y =
    x*(X.aux (X.first x y) (X.second x y)-w*X.second x y)-
    y*(X.lin (X.first x y) (X.second x y)-w*X.first x y) := by
  dsimp [axis,Cub.hom,Phys.aux,Phys.lin,Phys.first,Phys.second]; ring

variable {X : Phys} {B : Axes} {w : ℝ*} {P : Model} {q : ℝ}
variable (e : Adapted X P B w q)
include e

theorem axis_transform (x y : ℝ*) :
    B.det*(axis X w).hom x y =
      w^2*(B.r x y*P.F (B.r x y) (B.t x y)+P.e*B.t x y*P.J (B.r x y) (B.t x y)) := by
  rw [axis_form]
  have he (u v : ℝ*) :
      B.det*(x*(X.aux u v-w*v)-y*(X.lin u v-w*u)) =
      B.r x y*(B.t (X.lin u v) (X.aux u v)-w*B.t u v)-
      B.t x y*(B.r (X.lin u v) (X.aux u v)-w*B.r u v) := by
    unfold Axes.det Axes.t Axes.r; ring
  rw [he,e.ty,e.rx,e.fx,e.jy]
  ring

theorem axis_root : (axis X w).ev (-B.k/B.l) = 0 := by
  have hn := e.axes.2.2.2.ne one_ne_zero
  have he : B.t 1 (-B.k/B.l) = 0 := by unfold Axes.t; field_simp; ring
  apply mul_left_cancel₀ e.ne
  rw [Cub.ev,axis_transform e,he]; simp [Model.F]

omit e in
theorem nontrivial_cubic {T : Cub} (h : ∃ x y, T.hom x y ≠ 0) :
    ∃ y, T.a+T.b*y+T.c*y^2+T.d*y^3 ≠ 0 := by
  by_contra! hn
  obtain ⟨x,y,he⟩ := h
  have ha : T.a = 0 := by simpa using hn 0
  have hb : T.b = 0 := by
    by_contra h'
    obtain ⟨u,hu⟩ := nonzero_poly h' T.a T.c T.d
    exact hu (hn u)
  have hc : T.c = 0 := by linear_combination (hn 1+hn (-1))/2-ha
  have hd : T.d = 0 := by linear_combination hn 1-ha-hb-hc
  exact he (by simp [Cub.hom,ha,hb,hc,hd])

theorem axis_nonzero : ∃ x y, (axis X w).hom x y ≠ 0 := by
  refine ⟨B.l-B.j,B.i-B.k,?_⟩
  have h := axis_transform e (B.l-B.j) (B.i-B.k)
  rw [show B.r (B.l-B.j) (B.i-B.k) = B.det by unfold Axes.r Axes.det; ring,
    show B.t (B.l-B.j) (B.i-B.k) = B.det by unfold Axes.t Axes.det; ring] at h
  have hh : Lim (1-P.d+P.e*(P.a+P.b+(1+P.c))) 1 := by
    simpa using (Lim.one.sub e.model.d).add
      (e.model.e.mul ((e.model.a.add e.model.b).add (Lim.one.add e.model.c)))
  apply right_ne_zero_of_mul (a := B.det)
  rw [h]
  convert mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (e.time.ne one_ne_zero))
    (pow_ne_zero 3 e.ne)) (hh.ne one_ne_zero) using 1
  dsimp [Model.F,Model.J]; ring

end DH5.Pathway
end
