module

public import Solution.WindowUnique

/-! ### Recovering the normalized coefficient errors from the cubic -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {P : Model} {r x y d : ℝ*} {q : ℝ}

theorem Cub.small (P : Cub) (hw : ∀ x y, Bdd x → Bdd y → Tiny d (P.hom x y)) :
    P.Small d := by
  have ha := hw 1 0 Lim.one.bdd Lim.zero.bdd
  have hd := hw 0 1 Lim.zero.bdd Lim.one.bdd
  have hp := hw 1 1 Lim.one.bdd Lim.one.bdd
  have hn := hw 1 (-1) Lim.one.bdd Lim.one.neg.bdd
  norm_num [hom] at ha hd hp hn
  have h₂ := Lim.two
  have hb := (((hp.sub hn).div h₂ (by norm_num)).sub hd)
  have hc := (((hp.add hn).div h₂ (by norm_num)).sub ha)
  refine ⟨ha,?_,?_,hd⟩
  · convert hb using 1; ring
  convert hc using 1; ring

namespace Model
variable (P : Model) (r : ℝ*)
def S := P.M r/P.D r
def A := P.P₁ r/P.D r
def T := P.c+3*P.d*r
def B := P.S r*(2*(1-P.A r)*P.E r-P.T r)
def C := P.S r^2*(-(1-P.A r)*P.E r^2+P.E r*P.T r-P.D r*P.d)
def R := P.S r*(-P.D r*P.e+2*P.E r*P.e*r-P.E r^2*P.S r)
def slope := 2*P.A r*P.h r+2+P.h r-P.B r
def intercept :=
  P.A r*P.h r^2+(2+P.h r)*P.h r-P.B r*P.h r+P.C r-P.R r

def Control (m : ℝ*) := |m| ≤ |P.slope r|+|P.intercept r|+|P.h r|

variable {P r}

theorem Close.coef (h : P.Close 1) (hs : P.H.Small d) :
    Tiny d P.a ∧ Tiny d (P.b-1) ∧ Tiny d P.c ∧ Tiny d (P.d-P.e) := by
  obtain ⟨ha,hb,hc,hd⟩ := hs
  dsimp [Model.H] at ha hb hc hd
  have h₀ : Tiny d P.a := by simpa using ha.neg
  have h₁ : Tiny d (P.b-1) := by
    convert (h₀.left h.e.bdd).sub hb using 1; ring
  have h₂ : Tiny d P.c := by
    have hl := Lim.one.add h.e
    convert (((hd.sub hc).add (h₁.left h.e.bdd))).div hl (by norm_num) using 1
    rw [eq_div_iff (hl.ne (by norm_num))]
    ring
  have h₃ : Tiny d (P.d-P.e) := by
    convert (h₂.left h.e.bdd).sub hd using 1; ring
  exact ⟨h₀,h₁,h₂,h₃⟩

theorem Close.root_error (h : P.Close 1) (hr : Lim r (1-1)) (hg : P.G r = 0)
    (hs : P.H.Small d) : Tiny d r := by
  have hk : Lim (P.b+P.c*r+P.d*r^2) 1 := by
    simpa using (h.b.add (h.c.mul hr)).add (h.d.mul (hr.pow 2))
  have hh := (h.coef hs).1.neg.div hk one_ne_zero
  convert hh using 1
  rw [eq_div_iff (hk.ne one_ne_zero)]
  unfold G at hg
  linear_combination hg
end Model

end DH5.Window
end
