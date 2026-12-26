module

public import Solution.SharpReturn

/-! ### The endpoint distances and the regular derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide.Sharp

open Infinity Chart
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m f g : ℝ → ℝ}
    (h : Sharp p c C u z m f g)
include h

theorem shift :
    delta p c C u ≤ 2*(c-u.l) ∧ c-u.l ≤ 2*delta p c C u := by
  have hh := abs_le.mp h.out.shift
  have hs := sub_pos.mpr h.lt
  have h₁ : 1/2 ≤ delta p c C u/(c-u.l) := by linarith only [hh.1,h.slim]
  have h₂ : delta p c C u/(c-u.l) ≤ 2 := by linarith only [hh.2,h.slim]
  exact ⟨(div_le_iff₀ hs).mp h₂,by linarith only [(le_div_iff₀ hs).mp h₁]⟩

theorem short_e : e p c u ≤ 8*u.w*delta p c C u := by
  have ht : 1/2 ≤ d p c C u/e p c u := by
    linarith only [(abs_le.mp h.d_shift).1,h.good.slim]
  linarith only [h.right_shift,(le_div_iff₀ h.e_pos).mp ht,
    mul_le_mul_of_nonneg_right h.joins.floor h.delta_pos.le]

theorem short_r : u.r-c ≤ 32*u.w*delta p c C u := by
  rw [h.e_eq]
  linarith only [h.short_e,mul_le_mul_of_nonneg_right
    (mul_le_mul h.joins.range.2 h.ref.c_range.2 h.ref.pos.le (by norm_num)) h.e_pos.le]

theorem short : u.r-c ≤ c-u.l := by
  linarith only [h.short_r,h.shift.1,h.delta_pos,
    mul_le_mul_of_nonneg_right h.joins.outlet.small h.delta_pos.le]

theorem strict : Q p c u.l < Exterior.h p u.l u.r * Q p c u.r := h.inequality h.short

theorem pulse_eq :
    pulse p C u u.s/J p c = 1+stiff p c (left C) u.s*delta p c C u := by
  have hh := ode h.root ((graph_left h.joins.orbit).ne u.s)
  rw [h.zero,mul_zero,zero_div,add_zero] at hh
  rw [pulse,signal,Scalar.departure,deriv_const',zero_sub,div_eq_iff h.ref.hj.ne']
  change -F p u.s (left C u.s) = _
  unfold stiff
  have he := h.delta_eq
  unfold offset at he
  linear_combination -hh + K p c u.s (left C u.s)*he

theorem right :
    J p c*c*α u*fR p C u ≤ deriv u.lower u.b := by
  have hn := h.ref.neg.ne
  have ht := h.joins.reverse.output
  unfold Finite.Output at ht
  rw [Cuts.lower,d_comp ht.route.1 (Finite.slope_smooth hn),ht.first,
    Finite.slope_d hn,Scalar.departure,Finite.ray_d,← Finite.attach h.joins.orbit h.ref.neg]
  have hx : α u ∈ Icc (-64) (α u) := ⟨by linarith only [h.ref.range.1],le_rfl⟩
  have hr := ode h.root ((graph_U h.joins.orbit).ne (α u))
  rw [h.zero,mul_zero,zero_div,add_zero] at hr
  have hs := mul_nonpos_of_nonpos_of_nonneg ((h.ref.contract hx).trans (by norm_num))
    (above h.root h.joins.orbit (α u)).le
  change _ = stiff p c (U C) (α u)*offset p c (U C) (α u) at hr
  have hv := hr.le.trans hs
  have ha : 0 < α u := (by norm_num : (0:ℝ)<1/2).trans_le h.ref.range.1
  have he := above h.root h.joins.orbit (α u)
  rw [offset,base,h.ref.attach] at he
  have he' : J p c*c ≤ (a C u-F p (α u) (U C (α u)))*α u := by
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg hv ha.le]
  rw [show 1/u.b^2 = (α u)^2 by rw [α,Finite.slope,neg_sq,inv_pow,one_div]]
  change _ ≤ (a C u-F p (α u) (U C (α u)))*fR p C u*α u^2
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' ha.le)
    (show 0 ≤ fR p C u from (Real.exp_pos _).le)]

theorem first :
    -deriv m u.X * deriv u.lower u.b = rate p C * (pulse p C u u.s*fL p C u*u.s) := by
  have he := (Bottom.jet h.cmp.bottom (x := left C 64)
    (by rw [Bottom.enter h.joins.orbit]; exact h.cmp.input)).1
  rw [Bottom.enter h.joins.orbit] at he
  rw [neg_mul,h.cmp.leg.first,he,neg_mul,neg_neg,(h.cmp.leg.leg.jets h.joins).1]
  rfl

end DH5.Guide.Sharp
end
