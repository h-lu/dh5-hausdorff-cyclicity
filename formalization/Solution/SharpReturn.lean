module

public import Solution.ExactRoutes

/-! ### The return inequality normalized by the two line distances -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Chart

def inRate (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (f : ℝ → ℝ) :=
  (step f u.b / Upper.B p u.top.pos) / (d p c C u/e p c u)
def outRate (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (g : ℝ → ℝ) :=
  (u.s*step g u.X/(u.l*Left.B p u.out.pos))/(delta p c C u/(c-u.l))

structure Sharp (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (z m f g : ℝ → ℝ) : Prop
    extends Exact p c C u z m where
  inc : Incoming p c C u f
  out : Outgoing p c C u g
  slim : size u ≤ 1/100000

theorem relative_accuracy {a b c r : ℝ} (hb : |b-1| ≤ 1/2) (hc : 0 < c)
    (he : |(a-b)/c| ≤ 16*(34*r)) : |a/b-1| ≤ 1088*r*c := by
  have hp : 1/2 ≤ b := by linarith only [(abs_le.mp hb).1]
  have hn : 0 < b := (by norm_num : (0:ℝ)<1/2).trans_le hp
  rw [abs_div,abs_of_pos hc,div_le_iff₀ hc] at he
  rw [show a/b-1 = (a-b)/b by rw [sub_div,div_self hn.ne'],abs_div,abs_of_pos hn,div_le_iff₀ hn]
  have hr : 0 ≤ r*c := by linarith only [he,abs_nonneg (a-b)]
  linarith only [he,mul_le_mul_of_nonneg_left hp hr]

namespace Sharp

variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m f g : ℝ → ℝ}
    (h : Sharp p c C u z m f g)
include h

theorem in_bound : |inRate p c C u f-1| ≤ 1088*width C u*e p c u :=
  relative_accuracy (h.d_shift.trans (by linarith only [h.good.slim])) h.e_pos h.inc.accuracy

theorem out_bound : |outRate p c C u g-1| ≤ 1088*size u*(c-u.l) :=
  relative_accuracy (h.out.shift.trans (by linarith only [h.slim])) (sub_pos.mpr h.lt) h.out.accuracy

theorem in_pos : 0 < inRate p c C u f := by
  have ht : e p c u ≤ 4 := by
    unfold e limitPoint
    linarith only [h.joins.estimate.location.2,(abs_le.mp h.high_bound).1]
  linarith only [(abs_le.mp h.in_bound).1,mul_le_mul h.good.slim ht h.e_pos.le (by norm_num)]

theorem out_pos : 0 < outRate p c C u g := by
  have ht : c-u.l ≤ 2 := by linarith only [h.ref.c_range.2,h.joins.pos]
  linarith only [(abs_le.mp h.out_bound).1,mul_le_mul h.slim ht (sub_nonneg.mpr h.lt.le) (by norm_num)]

theorem P_r : 0 < P p u.r := (by norm_num : (0:ℝ)<1/4).trans_le h.cmp.upper_P.1
theorem denom : 0 < Upper.denom p u.r :=
  add_pos (mul_pos (sq_pos_of_pos h.joins.ends.r_pos) h.P_r) (mul_pos h.joins.ends.r_pos h.joins.sharp)

theorem step_in :
    step f u.b = inRate p c C u f * d p c C u * u.r * c * Q p c u.r / Upper.denom p u.r := by
  have hd := h.ref.d_pos
  have hr := h.joins.ends.r_pos
  have hc := h.ref.pos
  have he := h.e_pos
  have hq := h.qb
  have hn := h.denom
  have hh : Upper.B p u.top.pos = G p u.r / Upper.denom p u.r :=
    Upper.B_eq _ (h.joins.estimate.location.2.trans (by norm_num : (-1:ℝ)/2 < 0)).ne
  rw [inRate,hh,factor p c u.r,h.zero,zero_add,h.e_eq]
  field_simp

theorem step_out :
    -step g u.X = outRate p c C u g * delta p c C u * Q p c u.l / (u.s*P p u.l) := by
  have hd := h.delta_pos
  have hs := h.joins.outlet.s_pos
  have he := h.joins.pos
  have hq := h.qa
  have hp := h.joins.P_pos
  have ht := sub_pos.mpr h.lt
  rw [outRate,Joined.left_speed,factor p c u.l,h.zero,zero_add,show u.l-c = -(c-u.l) by ring]
  field_simp

theorem f_pos : 0 < step f u.b := by
  rw [h.step_in]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos h.in_pos h.ref.d_pos)
    h.joins.ends.r_pos) h.ref.pos) h.qb) h.denom

theorem g_neg : step g u.X < 0 := by
  rw [← neg_pos,h.step_out]
  exact div_pos (mul_pos (mul_pos h.out_pos h.delta_pos) h.qa)
    (mul_pos h.joins.outlet.s_pos h.joins.P_pos)

theorem compare : step f u.b * bridge p C u ≤ (-deriv m u.X)*(-step g u.X) := by
  let v := middleMap p u.t ∘ f
  have hv := (LogSlope.act h.joins.orbit ((by norm_num : (-1:ℝ)<0).trans h.joins.center.pos))
  have hr : Route (normalField p) (LogSlope.point (-1)) (LogSlope.point u.t) (f u.b)
      (middleMap p u.t) := by rw [h.inc.endpoint]; exact hv.route
  have hh : Route (normalField p) (Upper.start (a C u)) (LogSlope.point u.t)
      (m u.X) v := by rw [h.cmp.leg.arrives]; exact hr.comp h.inc.route
  have hm := h.cmp.leg.route
  have hc : Compare (normalField p) (u.start C) (LogSlope.point u.t) u.X (v ∘ m) g := by
    refine ⟨hh.comp hm,h.out.route,?_,step_ne h.g_neg.ne⟩
    rw [comp_apply,h.cmp.leg.arrives,h.out.endpoint]
    unfold v; rw [comp_apply,h.inc.endpoint]; exact hv.endpoint
  have ht := (hc.normal rfl h.joins.section.1 h.joins.orbit).1 h.cmp.nonattracting
  rw [d_comp hh.1 hm.1,h.cmp.leg.arrives,div_eq_mul_inv,mul_assoc] at ht
  have he : step v u.b = step f u.b*bridge p C u := by
    rw [step_comp hr.1 h.inc.route.1,h.inc.endpoint]; rfl
  have hp := inv_pos.mp (show 0 < (deriv v u.b)⁻¹ from (mul_pos h.f_pos (bridge_pos h.joins)).trans_eq he.symm)
  rw [← he,step,inv_le_iff_one_le_mul₀ hp,neg_mul_neg,mul_comm]
  exact ht

end Sharp

end DH5.Guide
end
