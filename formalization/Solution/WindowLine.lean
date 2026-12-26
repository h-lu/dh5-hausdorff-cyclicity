module

public import Solution.WindowSlope

/-! ### The line equation and the cubic at its kernel direction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

namespace Model
def k (P : Model) (r : ℝ*) := (r-1)/(1+P.e*r)
def n (P : Model) (r x y : ℝ*) := P.D r/P.M r*(y-r*x)

variable {P : Model} {r x y d : ℝ*} {q : ℝ}

theorem Close.M (h : P.Close q) (hr : Bdd r) : Lim (P.M r) 1 := by
  simpa only [add_zero] using! Lim.one.add (h.e.mul_bdd (hr.pow 2))

theorem Close.D (h : P.Close q) (hr : Lim r (1-q)) : Lim (P.D r) 1 := by
  convert (h.b.add ((Lim.one.add (Lim.two.mul h.c)).mul hr)).add
    ((Lim.two.mul h.d).mul (hr.pow 2)) using 1
  · rfl
  ring

theorem Close.den (h : P.Close q) (hr : Bdd r) : Lim (1+P.e*r) 1 := by
  simpa only [add_zero] using Lim.one.add (h.e.mul_bdd hr)

theorem Close.k (h : P.Close q) (hr : Bdd r) : Bdd (P.k r) :=
  (hr.sub Lim.one.bdd).div (h.den hr) one_ne_zero

theorem Close.Hk (h : P.Close q) (hr : Bdd r) :
    P.H.ev (P.k r) = -(1+P.e)*((1+P.e*r)^2*P.G r+P.M r*P.L r)/(1+P.e*r)^3 := by
  have hn := (h.den hr).ne one_ne_zero
  dsimp [Cub.ev,Cub.hom,H,Model.k,G,L,Model.D,Model.M,E]
  field_simp
  ring

theorem Close.small_H (h : P.Close q) (hr : Bdd r)
    (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r)) : Tiny d (P.H.ev (P.k r)) := by
  rw [h.Hk hr]
  have hh := h.den hr
  exact (((hg.left (hh.pow 2).bdd).add (hl.left (h.M hr).bdd)).left
    (Lim.one.add h.e).neg.bdd).div (hh.pow 3) (by norm_num)

theorem Close.normal (h : P.Close q) (hr : Bdd r) (x y : ℝ*) :
    P.n r (P.F x y) (P.J x y)-P.n r (x-P.e*y) (x+y)*P.n r x y =
      P.D r/P.M r*(P.G r*x^2+P.L r/P.M r*(y-r*x)^2) := by
  have hn := (h.M hr).ne one_ne_zero
  unfold n
  field_simp
  unfold F J G L E Model.M Model.D
  ring

theorem Close.error (h : P.Close q) (hr : Lim r (1-q))
    (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r)) (hx : Bdd x) (hy : Bdd y) :
    Tiny d (P.n r (P.F x y) (P.J x y)-P.n r (x-P.e*y) (x+y)*P.n r x y) := by
  rw [h.normal hr.bdd]
  have hm := h.M hr.bdd
  exact ((hg.mul (hx.pow 2)).add ((hl.div hm one_ne_zero).mul
    ((hy.sub (hr.bdd.mul hx)).pow 2))).left ((h.D hr).div hm one_ne_zero).bdd

theorem Close.vanish (h : P.Close q) (hr : Bdd r) (he : y = P.k r*x) :
    P.n r (x-P.e*y) (x+y) = 0 := by
  rw [he,n]
  apply mul_eq_zero_of_right
  have hn := (h.den hr).ne one_ne_zero
  have hu : P.k r*(1+P.e*r) = r-1 := div_mul_cancel₀ _ hn
  linear_combination x*hu
end Model

end DH5.Window
end
