module

public import Solution.WindowControl

/-! ### Transport of the scale through a possibly singular limiting frame -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

def Cub.size (T : Cub) := |T.a|+|T.b|+|T.c|+|T.d|

theorem Cub.tiny_size {T : Cub} {d : ℝ*} (h : T.Small d) : Tiny d T.size := by
  have H {x : ℝ*} (hx : Tiny d x) : Tiny d |x| := hx.smaller (by rw [abs_abs])
  exact (((H h.1).add (H h.2.1)).add (H h.2.2.1)).add (H h.2.2.2)

theorem Cub.of_tiny {T : Cub} {d : ℝ*} (h : Tiny d T.size) : T.Small d := by
  have h₀ := le_abs_self T.size
  unfold size at h₀
  refine ⟨h.smaller ?_,h.smaller ?_,h.smaller ?_,h.smaller ?_⟩ <;>
    refine le_trans ?_ h₀ <;> linarith only [abs_nonneg T.a,abs_nonneg T.b,abs_nonneg T.c,abs_nonneg T.d]

namespace Sample
variable {X : Phys} {P : Model} {B : Axes} {w U V r m : ℝ*}
    (e : Sample X P B w U V 1)
include e

theorem adjugate (x y : ℝ*) :
    X.C.hom (B.l*x-B.j*y) (B.i*y-B.k*x) = -(w^2*B.det^2)*P.H.hom x y := by
  have hh := e.form (B.l*x-B.j*y) (B.i*y-B.k*x)
  rw [X.rotate_hom _ _ U V e.circle,
    show B.r (B.l*x-B.j*y) (B.i*y-B.k*x) = B.det*x by unfold Axes.r Axes.det; ring,
    show B.t (B.l*x-B.j*y) (B.i*y-B.k*x) = B.det*y by unfold Axes.t Axes.det; ring] at hh
  apply mul_left_cancel₀ e.ne
  rw [hh]
  unfold Cub.hom; ring

theorem regular_size (hr : Lim r (1-1)) (hg : P.G r = 0)
    (hc : P.Control r m) (hn : m ≠ 0) :
    ¬ Tiny (P.e^2*m) X.C.size := by
  intro hs
  apply hc.not_small e.model hr hg hn
  apply Cub.small
  intro x y hx hy
  obtain ⟨ha,hb,hc,hd⟩ := e.axes
  have hh := (Cub.of_tiny hs).hom ((hd.bdd.mul hx).sub (hb.bdd.mul hy))
    ((ha.bdd.mul hy).sub (hc.bdd.mul hx))
  rw [e.adjugate,neg_mul] at hh
  have ht := Lim.mul_bdd hh.neg ((e.condition.pow 2).div (e.time.pow 2) (by norm_num))
  rw [neg_neg,show w^2*B.det^2*P.H.hom x y/(P.e^2*m)*((P.e/B.det)^2/w^2) =
      P.H.hom x y/m by
    have hw := e.time.ne one_ne_zero
    have hp := e.model.pos.ne'
    have hu := e.ne
    field_simp] at ht
  exact ht

theorem second {d : ℝ*} (hr : Lim r (1-1)) (hg : P.G r = 0)
    (hc : P.Control r m) (hn : m ≠ 0) (hb : Bdd m)
    (hd : d ≠ 0) (hw : Bdd d)
    (hl : Tiny (Cub.measured d (P.e^2*m)) (P.L r)) :
    X.C.size ≠ 0 ∧ ∃ z, Lim z 0 ∧ Tiny d (V/U-X.tan z) ∧
      Tiny (Cub.measured d X.C.size) (X.C.ev z) := by
  have ha := e.regular_size hr hg hc hn
  have he := e.model.e
  have hp := e.model.pos.ne'
  have h₀ : Tiny (Cub.measured d (P.e^2*m)) (P.G r) := by rw [hg]; exact Tiny.zero _
  have hs := e.invariant hr h₀ hl
  have ht := e.read hr h₀ hl
  have hm : Cub.measured d (P.e^2*m) ≠ 0 := by unfold Cub.measured; positivity
  refine ⟨Tiny.ne ha,_,e.horiz hr,ht.scale hm ?_,hs.scale hm ?_⟩
  · rw [Cub.measured,mul_div_cancel_left₀ _ hd]
    exact hw.mul (hw.mul ((he.pow 2).bdd.mul hb))
  rw [Cub.measured,Cub.measured,mul_div_mul_left _ _ hd,mul_div_mul_left _ _ hd,
    mul_div_mul_left _ _ hd]
  exact Tiny.reverse ha
end Sample

end DH5.Window
end
