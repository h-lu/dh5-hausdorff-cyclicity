module

public import Solution.SideComparison

/-! ### Incoming and outgoing return germs with relative accuracy -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Track Chart

def bridge (p : Params) (C : Orbit) (u : Cuts) := step (middleMap p u.t) (LogSlope.value C (-1))

structure Incoming (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (f : ℝ → ℝ) : Prop where
  route : Route (normalField p) (Upper.start (a C u)) Upper.finish u.b f
  endpoint : f u.b = LogSlope.value C (-1)
  accuracy : |(step f u.b/Upper.B p u.top.pos-d p c C u/e p c u)/e p c u| ≤ 16*(34*width C u)

structure Outgoing (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (f : ℝ → ℝ) : Prop where
  route : Route ((-1:ℝ) • normalField p) (u.start C) (LogSlope.point u.t) u.X f
  endpoint : f u.X = LogSlope.value C u.t
  shift : |delta p c C u/(c-u.l)-1| ≤ 16*size u
  accuracy : |(u.s*step f u.X/(u.l*Left.B p u.out.pos)-delta p c C u/(c-u.l))/(c-u.l)| ≤
    16*(34*size u)

theorem bridge_pos {p : Params} {C : Orbit} {u : Cuts} (h : Joined p C u) :
    0 < bridge p C u :=
  inv_pos.mpr (LogSlope.act h.orbit ((by norm_num : (-1:ℝ)<0).trans h.center.pos)).pos

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
    (h : Exact p c C u z m)
include h

theorem incoming (hc : topControl p c C u) : ∃ f, Incoming p c C u f := by
  have hx := h.joins.front.arc
  have hw := h.ref.ha
  have ht : 0 < Time C u := hx.duration
  have hp (t) (hi : t ∈ Icc 0 (Time C u)) : (t,u.top.x t) ∈ Upper.domain p (a C u) ∧
      0 < Upper.σ p (a C u) t (u.top.x t) ∧
        HasDerivAt u.top.x (Upper.A p (a C u) t (u.top.x t)) t :=
    ⟨(hx.coord _ hi).2.1,div_pos (Upper.height_pos hw _) (hx.coord _ hi).2.1,(hx.coord _ hi).2.2.2⟩
  obtain ⟨τ,w,he,hr,hm,hv⟩ := Track.motion (Upper.frame p hw) (Upper.regular _ _) ht hp
    (hx.coord _ (right_mem_Icc.mpr ht.le)).2.2.1.ne'
  let d : Shot := ⟨u.top.x,u.top.y,τ⟩
  have hs := hr.1
  have hk := h.top_comparison hc hm
  rw [hx.initial] at he hs hv
  refine ⟨d.map (a C u),?_,?_,?_⟩
  · apply hr.reparam (g := id) contDiffAt_id hx.initial.symm
    · exact (d.jet _ hs).1
    · exact Eventually.of_forall fun r => by simp [Upper.start,Upper.Z,Upper.height]
    exact Eventually.of_forall fun r => by
      rw [show u.top.x (Time C u) = 1 from hx.terminal]; exact (Upper.physical hw _).symm
  · change Real.log (a C u) - τ u.b = _
    rw [he,Time,Upper.T,Upper.time,a,Upper.one h.joins.orbit,LogSlope.value]; ring
  rw [(d.rate _ hs).1,hv]
  exact hk

theorem outgoing (hc : SideControl p c C u) : ∃ f, Outgoing p c C u f := by
  have hx := h.joins.exit.arc
  have hv := pos_V h.joins.orbit.2 u.s
  have ht : 0 < T C u := hx.duration
  have hp (t) (hi : t ∈ Icc 0 (T C u)) : (t,u.out.x t) ∈ Left.domain p (V C u.s) ∧
      0 < Left.σ p (V C u.s) t (u.out.x t) ∧
        HasDerivAt u.out.x (Left.A p (V C u.s) t (u.out.x t)) t :=
    ⟨(hx.data _ hi).2.1,div_pos (Upper.height_pos hv _) (hx.data _ hi).2.1,(hx.data _ hi).2.2.2⟩
  obtain ⟨τ,w,he,hr,hm,hw⟩ := Track.motion (Left.frame p hv) (Left.regular _ _) ht hp
    (hx.data _ (right_mem_Icc.mpr ht.le)).2.2.1.2.ne
  let d : Shot := ⟨u.out.x,u.out.y,τ⟩
  have hs := hr.1
  obtain ⟨hk,hh⟩ := h.side_comparison hc hm
  rw [hx.initial] at he hs hw
  refine ⟨d.map (V C u.s),?_,?_,hk,?_⟩
  · apply hr.reparam (g := id) contDiffAt_id hx.initial.symm
    · exact (d.jet _ hs).1
    · exact Eventually.of_forall fun r => by simp [Cuts.start,Left.start,Left.Z,Upper.height]
    exact Eventually.of_forall fun r => by
      simp only [T,Left.Z,Upper.height,LogSlope.point,Shot.map,d,hx.terminal,
        Real.exp_log h.joins.center.pos,id,sub_eq_add_neg,Real.exp_add,Real.exp_log hv]
  · change Real.log (V C u.s)-τ (Real.log u.s) = _
    rw [he,T,Left.T,LogSlope.value]; ring
  rw [Cuts.X,(d.rate _ hs).1,hw]
  exact hh

end Exact

end DH5.Guide
end
