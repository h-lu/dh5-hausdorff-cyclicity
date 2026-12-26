module

public import Solution.WindowScale

/-! ### The scale cannot dominate every coefficient of the parallelism cubic -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

namespace Model
variable {P : Model} {r x y d : ℝ*} {q : ℝ}

theorem Close.small_jets (h : P.Close 1) (hr : Lim r (1-1)) (hg : P.G r = 0)
    (hs : P.H.Small d) :
    Tiny d (P.slope r) ∧ Tiny d (P.intercept r) ∧ Tiny d (P.h r) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.coef hs
  have i : Agree d 1 1 := Agree.num d 1
  have j : Agree d 2 2 := Agree.num d 2
  have k : Agree d 3 3 := Agree.num d 3
  have x := Agree.null hr.bdd (h.root_error hr hg hs)
  have e := Agree.same d h.e.bdd
  have b : Agree d P.b 1 := ⟨h.b.bdd,Lim.one.bdd,hb⟩
  have c := Agree.null h.c.bdd hc
  have g : Agree d P.d P.e := ⟨h.d.bdd,h.e.bdd,hd⟩
  have hm : Agree d (P.M r) 1 := by simpa using! i.add (e.mul x.sq)
  have hD : Agree d (P.D r) 1 := by
    simpa using! (b.add ((i.add (j.mul c)).mul x)).add ((j.mul g).mul x.sq)
  have hE : Agree d (P.E r) 1 := by simpa using! (i.add c).add (g.mul x)
  have hT : Agree d (P.T r) 0 := by simpa using! c.add ((k.mul g).mul x)
  have hL : Agree d (P.L r) 0 := by simpa using! (hE.mul hm).sub ((i.add (e.mul x)).mul hD)
  have hP : Agree d (P.P₁ r) 0 := by simpa using! x.sub (g.mul x.sq)
  have hs' {u : ℝ*} (a : ℝ*) (ha : Agree d u a) : Agree d (u/P.D r) a := by
    simpa only [div_one] using ha.div hD (h.D hr) Lim.one one_ne_zero one_ne_zero
  have hS : Agree d (P.S r) 1 := hs' _ hm
  have hA : Agree d (P.A r) 0 := hs' _ hP
  have hh : Agree d (P.h r) 0 := hs' _ hL
  have hB : Agree d (P.B r) 2 := by simpa using! hS.mul (((j.mul (i.sub hA)).mul hE).sub hT)
  have hC : Agree d (P.C r) (-1-P.e) := by
    simpa [C] using! hS.sq.mul ((((i.sub hA).neg.mul hE.sq).add (hE.mul hT)).sub (hD.mul g))
  have hR : Agree d (P.R r) (-1-P.e) := by
    have he := hS.mul (((hD.neg.mul e).add (((j.mul hE).mul e).mul x)).sub (hE.sq.mul hS))
    simpa [R,show -P.e-1 = -1-P.e by ring] using! he
  have hd' : Agree d (P.slope r) 0 := by
    simpa using! ((((j.mul hA).mul hh).add j).add hh).sub hB
  have hj' : Agree d (P.intercept r) 0 := by
    simpa using! ((((hA.mul hh.sq).add ((j.add hh).mul hh)).sub (hB.mul hh)).add hC).sub hR
  exact ⟨hd'.tiny,hj'.tiny,hh.tiny⟩

theorem Control.not_small (h : P.Close 1) (hr : Lim r (1-1)) (hg : P.G r = 0)
    (hc : P.Control r d) (hn : d ≠ 0) : ¬ P.H.Small d := by
  intro hs
  obtain ⟨ha,hb,hh⟩ := h.small_jets hr hg hs
  have H {x : ℝ*} (hx : Tiny d x) : Tiny d |x| :=
    hx.smaller (by rw [abs_abs])
  apply Tiny.self hn
  apply (((H ha).add (H hb)).add (H hh)).smaller
  exact le_trans hc (le_abs_self _)
end Model

end DH5.Window
end
