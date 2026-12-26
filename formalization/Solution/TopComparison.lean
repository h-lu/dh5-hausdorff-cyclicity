module

public import Solution.TopFine

/-! ### Relative secant estimate at the incoming upper cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Track

def topControl (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) :=
  (∀ t ∈ Icc 0 (Time C u), quality p c C u t) ∧
  Control (Upper.A p (a C u)) (Upper.B p) u.top.x (Time C u) (Upper.error C u.b)

theorem top_control {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} {u : ℕ → Cuts}
    (h : Series p C u) (hc : Tendsto c atTop (𝓝 1)) (hl : ∀ᶠ i in atTop, LSimple (p i) (c i)) :
    ∀ᶠ i in atTop, topControl (p i) (c i) (C i) (u i) :=
  (quality_lim h hc hl).and (Upper.control h.data.bad.toSequence h.data.right.limit
    (h.data.top.mono fun _ hi => hi.arc))

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
    (h : Exact p c C u z m)
include h

theorem high_bound : |high p c 0| ≤ 2 := by
  have hc := h.ref.pos
  rw [high,abs_div,zero_div,add_zero,abs_neg,abs_one,abs_of_pos hc,div_le_iff₀ hc]
  linarith only [h.ref.c_range.1]

theorem y_range {t : ℝ} (ht : t ∈ Icc 0 (Time C u)) :
    u.top.y t ∈ Icc u.top.pos 1 := by
  have tr := h.joins.front.transit
  have he : u.top.y (Upper.T C u.b) = 1 := tr.last.trans h.joins.front.arc.terminal
  have hs : u.top.y 0 < u.top.y (Upper.T C u.b) := by
    rw [he]; exact h.joins.estimate.location.2.trans (by norm_num)
  rw [← he]
  exact tr.range hs _ ht

theorem top_comparison {w : ℝ → ℝ} (hc : topControl p c C u)
    (hm : Motion (Upper.A p (a C u)) u.top.x (Time C u) w) :
    |(w 0/Upper.B p u.top.pos - d p c C u/e p c u)/e p c u| ≤ 16*(34*width C u) := by
  let f := fun t => u.top.x t-high p c (Ht C u t)
  let g := fun t => u.top.y t-high p c 0
  have tr := h.joins.front.transit
  have hv := h.ref.width_pos
  have hw := h.good.slim
  have hn : f 0 = d p c C u := by simp [f,d,h.joins.front.arc.initial,Ht,Upper.height]
  have hx : u.top.x (Time C u) = 1 := h.joins.front.arc.terminal
  have hy : u.top.y (Time C u) = 1 := tr.last.trans hx
  have hi : 128*Upper.error C u.b ≤ width C u := by
    nlinarith only [h.ref.width_sq,hv,hw]
  rw [← hn]
  apply Secant.accuracy (d := f) (e := g) (u := w) (w := Upper.B p ∘ u.top.y)
    (k := fun t => R p c (u.top.x t) (Ht C u t)) (j := fun t => R p c (u.top.y t) 0)
    (r := fun t => Rt p c (u.top.x t) (Ht C u t)) (s := fun t => Rt p c (u.top.y t) 0)
    (T := Time C u)
  refine ⟨tr.time.le,hv,hw.trans (by norm_num),?_,tr.ne,?_,?_,?_,?_,?_,
    fun t ht => (hc.1 _ ht).error,?_,?_,terminal_ratio tr.toProjection hc.2 hm
      (Real.sqrt_pos.mpr h.ref.ha) hi⟩
  · intro t ht
    exact (show 0 < g t from h.e_pos.trans_le (sub_le_sub_right (h.y_range ht).1 _)).ne'
  · intro t ht
    have ha := (h.joins.front.arc.coord t ht).2
    have hd := upper_ode h.root h.ref.pos
      (show 0 < Upper.f p (u.top.x t) (Ht C u t) from ha.1).ne' ha.2.2
    rw [h.zero,zero_mul,add_zero] at hd
    exact hd
  · intro t ht
    have he := h.ref.model ht
    rw [h.zero,zero_mul,add_zero] at he
    have hd := (tr.ode _ ht).sub_const (high p c 0)
    rw [comp_apply,he] at hd
    exact hd
  · intro t ht
    have hd := hm.ode t ht
    rw [top_deriv h.root h.ref.pos h.zero (show 0 < Upper.f p (u.top.x t) (Ht C u t) from
      (h.joins.front.arc.coord t ht).2.1).ne'] at hd
    exact hd
  · intro t ht
    have hd := tr.speed _ ht
    have hf := (h.joins.estimate.bounds _ (h.y_range ht)).1.1
    simp only [comp_apply,projected_deriv h.root h.ref.pos h.zero
      (show Upper.f p (u.top.y t) 0 ≠ 0 by linarith only [hf])] at hd
    exact hd
  · intro t ht
    apply (hc.1 t ht).bound
    · have he := (h.good.closing t ht.1).trans (decay_le hv.le ht.1)
      unfold f
      linarith only [abs_sub (u.top.x t) (high p c (Ht C u t)),h.ref.x ht,h.high_bound,
        abs_sub_abs_le_abs_sub (high p c (Ht C u t)) (high p c 0),
        abs_sub_comm (high p c (Ht C u t)) (high p c 0),he,hw]
    have hh := h.y_range ht
    have hb : |u.top.y t| ≤ 2 := abs_le.mpr
      ⟨h.joins.estimate.location.1.le.trans hh.1,hh.2.trans (by norm_num)⟩
    exact (abs_sub _ _).trans (by linarith only [hb,h.high_bound])
  · unfold g
    rw [hy,high,zero_div,add_zero,neg_div]
    apply le_trans _ (le_abs_self _)
    linarith only [div_pos one_pos h.ref.pos]
  unfold f g
  rw [hy,hx,sub_sub_sub_cancel_left]
  exact h.good.closing _ tr.time.le

end Exact

end DH5.Guide
end
