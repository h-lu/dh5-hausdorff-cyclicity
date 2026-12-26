module

public import Solution.WindowOrder

/-! ### Four separated slopes control a homogeneous cubic -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {x y z d w : ℝ*} {r s : ℝ}

theorem Tiny.cancel {v : ℝ*} (h : Tiny (w*d) (v*x))
    (hw : w ≠ 0) (hv : ¬ Tiny w v) : Tiny d x := by
  have e := Lim.mul_bdd h (Tiny.reverse hv)
  have he : v*x/(w*d)*(w/v) = x/d := by
    have hn := Tiny.ne hv
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  rwa [he] at e

structure Cub where
  a : ℝ*
  b : ℝ*
  c : ℝ*
  d : ℝ*

namespace Cub
def hom (P : Cub) (x y : ℝ*) := P.a*x^3+P.b*x^2*y+P.c*x*y^2+P.d*y^3
def ev (P : Cub) (x : ℝ*) := P.hom 1 x
def fst (P : Cub) (x y : ℝ*) := P.b+P.c*(x+y)+P.d*(x^2+x*y+y^2)
def snd (P : Cub) (x y z : ℝ*) := P.c+P.d*(x+y+z)
def Small (P : Cub) (v : ℝ*) := Tiny v P.a ∧ Tiny v P.b ∧ Tiny v P.c ∧ Tiny v P.d

variable {P : Cub} {t v : ℝ*}

theorem sub (P : Cub) (x y : ℝ*) : P.ev x-P.ev y = (x-y)*P.fst x y := by
  unfold ev hom fst; ring

theorem small_fst (hw : w ≠ 0) (hx : Tiny (w*v) (P.ev x))
    (hy : Tiny (w*v) (P.ev y)) (ha : ¬ Tiny w (x-y)) : Tiny v (P.fst x y) := by
  have h := hx.sub hy
  rw [sub] at h
  exact h.cancel hw ha

theorem small_snd (hw : w ≠ 0) (hx : Tiny (w*v) (P.fst x y))
    (hy : Tiny (w*v) (P.fst x z)) (ha : ¬ Tiny w (y-z)) : Tiny v (P.snd x y z) := by
  have h := hx.sub hy
  rw [show P.fst x y-P.fst x z = (y-z)*P.snd x y z by unfold fst snd; ring] at h
  exact h.cancel hw ha

def measured (w v : ℝ*) := w*(w*(w*v))

theorem measure_le (hw : w ≠ 0) (hb : Bdd w) {x : ℝ*} (hx : Tiny (w*v) x) :
    Tiny v x := by
  have he := Lim.mul_bdd hx hb
  rw [div_mul_eq_mul_div,mul_comm x, mul_div_mul_left _ _ hw] at he
  exact he

theorem interpolate (hw : w ≠ 0) (hb : Bdd w) (bx : Bdd x) (by' : Bdd y) (bz : Bdd z)
    (hx : Tiny (measured w v) (P.ev x)) (hy : Tiny (measured w v) (P.ev y))
    (hz : Tiny (measured w v) (P.ev z)) (ht : Tiny (measured w v) (P.ev t))
    (xy : ¬ Tiny w (x-y)) (xz : ¬ Tiny w (x-z)) (xt : ¬ Tiny w (x-t))
    (yz : ¬ Tiny w (y-z)) (yt : ¬ Tiny w (y-t)) (zt : ¬ Tiny w (z-t)) :
    P.Small v := by
  have a := small_fst hw hx hy xy
  have b := small_fst hw hx hz xz
  have c := small_fst hw hx ht xt
  have p := small_snd hw a b yz
  have q := small_snd hw a c yt
  have hh := p.sub q
  rw [show P.snd x y z-P.snd x y t = (z-t)*P.d by unfold snd; ring] at hh
  have hd := hh.cancel hw zt
  have hc := (measure_le hw hb p).sub (hd.mul ((bx.add by').add bz))
  rw [snd,add_sub_cancel_right] at hc
  have h₁ := (measure_le hw hb (measure_le hw hb a)).sub
    (hd.mul (((bx.pow 2).add (bx.mul by')).add (by'.pow 2)))
  rw [fst,add_sub_cancel_right] at h₁
  have h₂ := h₁.sub (hc.mul (bx.add by'))
  rw [add_sub_cancel_right] at h₂
  have h₃ := measure_le hw hb (measure_le hw hb (measure_le hw hb hx))
  simp only [ev,hom,one_pow,mul_one] at h₃
  have h₄ := ((h₃.sub (hd.mul (bx.pow 3))).sub (hc.mul (bx.pow 2))).sub (h₂.mul bx)
  simp only [add_sub_cancel_right] at h₄
  exact ⟨h₄,h₂,hc,hd⟩

theorem Small.hom (h : P.Small v) (hx : Bdd x) (hy : Bdd y) :
    Tiny v (P.hom x y) :=
  (((h.1.mul (hx.pow 3)).add ((h.2.1.mul (hx.pow 2)).mul hy)).add
    ((h.2.2.1.mul hx).mul (hy.pow 2))).add (h.2.2.2.mul (hy.pow 3))
end Cub

end DH5.Window
end
