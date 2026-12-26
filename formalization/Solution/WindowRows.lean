module

public import Solution.WindowFrame

/-! ### Divergence determines the limits of the rows in physical coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

structure Adapted (X : Phys) (P : Model) (B : Axes) (w : ℝ*) (q : ℝ) : Prop
    extends Frame X P B w where
  phys : X.Close
  model : P.Close q
  time : Lim w 1

namespace Adapted

variable {X : Phys} {P : Model} {B : Axes} {w : ℝ*} {q : ℝ}
    (e : Adapted X P B w q)
include e

theorem solve (x y : ℝ*) :
    X.dx*(X.lin x y-w*x)+X.dy*(X.aux x y-w*y) =
      w^2*((3+2*P.c)*B.r x y-P.b*P.e*B.t x y) := by
  rw [e.trace.1,e.trace.2]
  have h₁ := e.rx x y
  have h₂ := e.ty x y
  unfold Axes.r Axes.t at *
  linear_combination w*P.b*h₁+w*(3+2*P.c)*h₂

theorem trace_limit : Lim X.dx 0 ∧ Lim X.dy 3 := by
  refine ⟨?_,?_⟩
  · simpa [Phys.dx] using (Lim.two.mul e.phys.p).add e.phys.t
  convert e.phys.q.add (Lim.two.mul e.phys.u) using 1
  all_goals norm_num [Phys.dy]

theorem rows (x y : ℝ*) {a b : ℝ} (hx : Lim x a) (hy : Lim y b) :
    Lim (B.r x y) 0 ∧ Lim (B.t x y) b := by
  have h₁ : Lim (X.lin x y) a := by simpa [Phys.lin] using (e.phys.a.mul hx).add (e.phys.b.mul hy)
  have h₂ : Lim (X.aux x y) b := by simpa [Phys.aux] using (e.phys.c.mul hx).add (e.phys.d.mul hy)
  have hd := e.trace_limit
  have ha := (hd.1.mul (h₁.sub (e.time.mul hx))).add (hd.2.mul (h₂.sub (e.time.mul hy)))
  rw [e.solve] at ha
  have hb := (hd.1.mul hx).add (hd.2.mul hy)
  rw [e.trace.1,e.trace.2,show w*(P.b*B.i+(3+2*P.c)*B.k)*x+w*(P.b*B.j+(3+2*P.c)*B.l)*y =
    w*(P.b*B.r x y+(3+2*P.c)*B.t x y) by unfold Axes.r Axes.t; ring] at hb
  let V := 3+2*P.c
  have hv : Lim V 3 := by simpa [V] using Lim.three.add (Lim.two.mul e.model.c)
  have h₃ := (hv.mul ha).add (((e.time.mul e.model.b).mul e.model.e).mul hb)
  have h₄ := ((e.time.mul hv).mul hb).sub (e.model.b.mul ha)
  let D := w^2*(V^2+P.b^2*P.e)
  have hD : Lim D (1^2*(3^2+q^2*0)) :=
    (e.time.pow 2).mul ((hv.pow 2).add ((e.model.b.pow 2).mul e.model.e))
  have hD' := hD.ne (by norm_num)
  have he₁ := h₃.div hD (by norm_num)
  have he₂ := h₄.div hD (by norm_num)
  constructor
  · convert he₁ using 1
    · rw [eq_div_iff hD']; unfold D V; ring
    ring
  convert he₂ using 1
  · rw [eq_div_iff hD']; unfold D V; ring
  ring

theorem axes : Lim B.i 0 ∧ Lim B.j 0 ∧ Lim B.k 0 ∧ Lim B.l 1 := by
  have h₁ := e.rows _ _ Lim.one Lim.zero
  have h₂ := e.rows _ _ Lim.zero Lim.one
  simp only [Axes.r,Axes.t,mul_one,mul_zero,zero_add,add_zero] at h₁ h₂
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

theorem det : Bdd B.det := (e.axes.1.bdd.mul e.axes.2.2.2.bdd).sub
  (e.axes.2.1.bdd.mul e.axes.2.2.1.bdd)

end Adapted

end DH5.Window
end
