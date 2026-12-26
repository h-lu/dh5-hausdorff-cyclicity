module

public import Solution.WindowReading

/-! ### The unique real projective root in the first endpoint regime -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

def Model.RealRoots (P : Model) : Prop :=
  P.H.d ≠ 0 ∧ (∃ y, P.H.ev y = 0) ∧ ∀ y, P.H.ev y = 0 → Bdd y

variable {P : Model} {r x y d : ℝ*} {q : ℝ}

theorem Model.Close.simple (h : P.Close 0) (hx : Bdd x) (hy : Bdd y) :
    Lim (P.H.fst x y) 1 := by
  have hb : Lim P.H.b 1 := by simpa [H] using! (Lim.one.sub h.b).add (h.e.mul h.a)
  have hc : Lim P.H.c 0 := by simpa [H] using! ((h.e.mul h.b).sub h.d).sub h.c
  have hd : Lim P.H.d 0 := by simpa [H] using! (h.e.sub h.d).add (h.e.mul h.c)
  simpa only [add_zero] using! (hb.add (hc.mul_bdd (hx.add hy))).add
    (hd.mul_bdd (((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)))

theorem Model.Close.close_root (h : P.Close 0) (hx : Bdd x) (hy : Bdd y)
    (he : Tiny d (P.H.ev x)) (hz : P.H.ev y = 0) : Tiny d (x-y) := by
  have hh := P.H.sub x y
  rw [hz,sub_zero] at hh
  rw [hh] at he
  have hm := h.simple hx hy
  have hu := he.div hm one_ne_zero
  rwa [mul_div_cancel_right₀ _ (hm.ne one_ne_zero)] at hu

theorem Model.Close.proj (h : P.Close 0) (hr : P.RealRoots) (hy : P.H.ev y = 0)
    {u v : ℝ*} (he : P.H.hom u v = 0) : v = y*u := by
  by_cases hn : u = 0
  · simp [Cub.hom,hn,hr.1] at he
    simp [hn,he]
  have hv : P.H.ev (v/u) = 0 := by
    rw [Cub.ev,Cub.hom]
    field_simp
    unfold Cub.hom at he
    linear_combination he
  have hd := P.H.sub (v/u) y
  rw [hy,hv,sub_zero,eq_comm] at hd
  have hk := h.simple (hr.2.2 _ hv) (hr.2.2 _ hy)
  exact (div_eq_iff hn).mp (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
    (hk.ne one_ne_zero)))

def OnlyRoot (X : Phys) (s : ℝ*) := X.C.ev s = 0 ∧ ∀ t, X.C.ev t = 0 → t = s

namespace Sample
open Adapted
variable {X : Phys} {B : Axes} {w U V : ℝ*} (e : Sample X P B w U V 0)
include e

theorem unique (hr : P.RealRoots) (hy : P.H.ev y = 0) : OnlyRoot X (B.slope y) := by
  have hb := hr.2.2 _ hy
  have hn := (e.den hb).ne one_ne_zero
  have H (t : ℝ*) : B.det*X.C.ev t = -w^2*P.H.hom (B.r 1 t) (B.t 1 t) := by
    have he := e.form 1 t
    rwa [X.rotate_hom _ _ U V e.circle] at he
  constructor
  · apply mul_left_cancel₀ e.ne
    rw [H,(e.slope_val hb).1]
    rw [show ∀ u, P.H.hom u (y*u) = u^3*P.H.ev y from fun u => by
      unfold Cub.ev Cub.hom; ring,hy]
    ring
  intro t ht
  have he := (H t).symm
  rw [ht,mul_zero] at he
  have hw := e.time.ne one_ne_zero
  have hu := e.model.proj hr hy ((mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hw)))
  unfold Axes.t Axes.r at hu
  rw [Axes.slope,eq_div_iff hn,Axes.den]
  linear_combination hu

theorem first (h : P.RealRoots) (hr : Lim r (1-0)) (hg : Tiny d (P.G r)) (hl : P.L r = 0) :
    ∃ s, OnlyRoot X s ∧ Lim s 0 ∧ Tiny d (V/U-X.tan s) := by
  obtain ⟨y,hy⟩ := h.2.1
  have hb := h.2.2 _ hy
  have he : Tiny d (P.L r) := by rw [hl]; exact Tiny.zero _
  have hs := e.model.close_root (e.model.k hr.bdd) hb (e.model.small_H hr.bdd hg he) hy
  have ht := e.base.compare (e.horiz hr) (e.slope hb)
    (e.slope_inj (e.model.k hr.bdd) hb hs)
  refine ⟨_,e.unique h hy,e.slope hb,?_⟩
  simpa only [sub_add_sub_cancel] using (e.read hr hg he).add ht
end Sample

end DH5.Window
end
