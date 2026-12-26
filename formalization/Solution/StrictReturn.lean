module

public import Solution.SharpShift

/-! ### Strict product inequality forced by nonattraction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Chart

def lead (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) :=
  pulse p C u u.s/J p c * (fL p C u/kL p c C u)
def correction (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (f g : ℝ → ℝ) :=
  rate p C/ρ p c C * (kR p c C u/fR p C u) *
    (outRate p c C u g/(inRate p c C u f*bridge p C u)) *
    ((u.r+G p u.r/P p u.r)/c)
def weight (p : Params) (u : Cuts) := Exterior.h p u.l u.r * P p u.r/P p u.l

namespace Sharp
open Infinity Chart
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m f g : ℝ → ℝ}
    (h : Sharp p c C u z m f g)
include h

theorem raw :
    inRate p c C u f * d p c C u * u.r * c * Q p c u.r / Upper.denom p u.r *
      bridge p C u * (J p c*c*α u*fR p C u) ≤
    rate p C * (pulse p C u u.s*fL p C u*u.s) *
      (outRate p c C u g * delta p c C u * Q p c u.l / (u.s*P p u.l)) := by
  rw [← h.step_in,← h.step_out,← h.first,mul_right_comm (-deriv m u.X)]
  apply (mul_le_mul_of_nonneg_left h.right (mul_pos h.f_pos (bridge_pos h.joins)).le).trans
  exact mul_le_mul_of_nonneg_right h.compare h.cmp.pos.le

theorem product :
    1 < lead p c C u * correction p c C u f g * weight p u := by
  have hJ := h.ref.hj
  have hC := h.ref.pos
  have hR := h.joins.ends.r_pos
  have hS := h.joins.outlet.s_pos
  have hP := h.P_r
  have hL := h.joins.P_pos
  have hd := h.denom
  have hδ := h.delta_pos
  have hi := h.in_pos
  have hb := bridge_pos h.joins
  have hn := h.ρ_pos
  have hk : 0 < kL p c C u := Real.exp_pos _
  have hk' : 0 < kR p c C u := Real.exp_pos _
  have hv : 0 < fR p C u := Real.exp_pos _
  have hv' : 0 < fL p C u := Real.exp_pos _
  have hp : 0 < pulse p C u u.s := h.joins.outlet.sign
  have ho := h.out_pos
  have hr := h.rate_pos
  have he := h.raw
  unfold lead correction weight
  rw [show (u.r+G p u.r/P p u.r)/c = Upper.denom p u.r/(u.r*c*P p u.r) by
    unfold Upper.denom; field_simp]
  field_simp at he
  field_simp
  apply lt_of_mul_lt_mul_right _ (mul_pos hδ h.qb).le
  have hat := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hd hr) hp) hv') ho) hδ
  have hs := he.trans_lt (mul_lt_mul_of_pos_left h.strict hat)
  linear_combination kR p c C u * hs -
    (inRate p c C u f * u.r * c * Q p c u.r * bridge p C u * J p c * fR p C u * P p u.l) *
      h.secant

end Sharp

end DH5.Guide
end
