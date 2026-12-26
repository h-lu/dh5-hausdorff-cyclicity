module

public import Solution.WindowDefect

/-! ### Calculation with bounded quantities up to an error of smaller order -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

structure Agree (d x y : ℝ*) : Prop where
  l : Bdd x
  r : Bdd y
  subtr : Tiny d (x-y)

namespace Agree
variable {x y z d w : ℝ*} {r s : ℝ}
variable {a b : ℝ*}

theorem same (d : ℝ*) (hx : Bdd x) : Agree d x x :=
  ⟨hx,hx,by rw [sub_self]; exact Tiny.zero d⟩
theorem num (d : ℝ*) (n : ℝ) : Agree d n n := same d (Lim.const n).bdd
theorem null (hx : Bdd x) (ht : Tiny d x) : Agree d x 0 :=
  ⟨hx,Lim.zero.bdd,by rwa [sub_zero]⟩
theorem tiny (h : Agree d x 0) : Tiny d x := by simpa only [sub_zero] using h.subtr

theorem add (h : Agree d x y) (k : Agree d a b) : Agree d (x+a) (y+b) := by
  refine ⟨h.l.add k.l,h.r.add k.r,?_⟩
  rw [show x+a-(y+b) = x-y+(a-b) by ring]; exact h.subtr.add k.subtr
theorem sub (h : Agree d x y) (k : Agree d a b) : Agree d (x-a) (y-b) := by
  refine ⟨h.l.sub k.l,h.r.sub k.r,?_⟩
  rw [sub_sub_sub_comm]; exact h.subtr.sub k.subtr
theorem neg (h : Agree d x y) : Agree d (-x) (-y) := by
  refine ⟨h.l.neg,h.r.neg,?_⟩
  rw [show -x - -y = -(x-y) by ring]; exact h.subtr.neg
theorem mul (h : Agree d x y) (k : Agree d a b) : Agree d (x*a) (y*b) := by
  refine ⟨h.l.mul k.l,h.r.mul k.r,?_⟩
  rw [show x*a-y*b = (x-y)*a+y*(a-b) by ring]
  exact (h.subtr.mul k.l).add (k.subtr.left h.r)
theorem div (h : Agree d x y) (k : Agree d a b) (ha : Lim a r) (hb : Lim b s)
    (hr : r ≠ 0) (hs : s ≠ 0) : Agree d (x/a) (y/b) := by
  refine ⟨h.l.div ha hr,h.r.div hb hs,?_⟩
  rw [div_sub_div _ _ (ha.ne hr) (hb.ne hs),show x*b-a*y = (x-y)*b-y*(a-b) by ring]
  exact ((h.subtr.mul k.r).sub (k.subtr.left h.r)).div (ha.mul hb) (mul_ne_zero hr hs)

theorem sq (h : Agree d x y) : Agree d (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h

theorem trans (h : Agree d x y) (k : Agree d y z) : Agree d x z :=
  ⟨h.l,k.r,by rw [← sub_add_sub_cancel x y z]; exact h.subtr.add k.subtr⟩
theorem symm (h : Agree d x y) : Agree d y x :=
  ⟨h.r,h.l,by simpa only [neg_sub] using h.subtr.neg⟩
end Agree

end DH5.Window
end
