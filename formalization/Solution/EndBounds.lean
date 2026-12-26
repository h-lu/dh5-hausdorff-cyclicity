module

public import Solution.PairTest

/-! ### Coefficient bounds in the projected exterior coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Joined

open Chart Exterior
variable {p : Params} {C : Orbit} {u : Cuts} (e : Joined p C u)
include e

theorem range : 1/2 ≤ u.r ∧ u.r ≤ 2 := by
  have hh := e.estimate.location
  have ha : 0 < -u.top.pos := by linarith only [hh.2]
  rw [Cuts.r,Upper.r,← inv_neg,le_inv_comm₀ (by norm_num) ha,inv_le_comm₀ ha (by norm_num)]
  constructor <;> norm_num <;> linarith only [hh.1,hh.2]

theorem precision : 0 < u.w^6 ∧ u.w^6 ≤ 1/1000000000000 :=
  ⟨pow_pos e.outlet.pos _, (pow_le_pow_left₀ e.outlet.pos.le e.outlet.small 6).trans (by norm_num)⟩

theorem interval {v : ℝ} (hv : v ∈ Icc u.l u.r) : v ∈ Icc u.t 64 :=
  ⟨e.t_lt.le.trans hv.1,hv.2.trans (e.range.2.trans (by norm_num))⟩

theorem absolute {v : ℝ} (hv : v ∈ Icc u.l u.r) :
    |G p v| ≤ 3*u.w^6*v^2 ∧ |gp p v| ≤ 4*u.w^6*v :=
  ⟨e.outlet.G_bound (e.interval hv),e.outlet.gp_bound (e.interval hv)⟩

theorem linear {v : ℝ} (hv : v ∈ Icc u.l u.r) :
    v/2 ≤ L₀ p v ∧ L₀ p v ≤ 2*v ∧ 3/4*v ≤ P p v ∧ P p v ≤ v := by
  have ht := e.interval hv
  have h₁ := (e.outlet.field.data ⟨e.outlet.le.trans ht.1,ht.2⟩).2.1
  have h₂ : P p v ≤ v := sub_le_self _ (mul_nonneg e.outlet.field.delta.le (sq_nonneg _))
  have hp := e.pos.trans_le hv.1
  have hx := (e.absolute hv).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e.precision.2 (by norm_num : (0:ℝ) ≤ 4)) hp.le)
  rw [correct]
  exact ⟨by linarith only [h₁,hp,(abs_le.mp hx).1],
    by linarith only [h₂,hp,(abs_le.mp hx).2],h₁,h₂⟩

theorem slope_bounds : 1/2 < Exterior.slope p ∧ Exterior.slope p < 2 := by
  have h₂ := abs_le.mp e.outlet.field.quad
  unfold Exterior.slope
  constructor <;> linarith only [h₂.1,h₂.2]

theorem ends : Ends p u.l u.r := by
  have hh := e.slope_bounds.1
  exact ⟨e.pos,e.order,e.outlet.field.delta,
    (half_pos e.pos).trans_le (e.linear (left_mem_Icc.mpr e.order.le)).1,
    (by norm_num : (0:ℝ) < 1/2).trans hh,by
      linarith only [hh,(le_abs_self p.a₁).trans ((a₁ p).trans e.outlet.field.tiny)],e.left,e.right⟩

theorem weights : u.l/8 ≤ Exterior.h p u.l u.r ∧ Exterior.h p u.l u.r ≤ 8*u.l ∧
    (u.r-u.l)/8 ≤ 1-Exterior.h p u.l u.r := by
  obtain ⟨h₁,h₂,_⟩ := e.linear (left_mem_Icc.mpr e.order.le)
  obtain ⟨h₃,h₄,_⟩ := e.linear (right_mem_Icc.mpr e.order.le)
  have hr : L₀ p u.r ≤ 4 := by linarith only [h₄,e.range.2]
  have hl : 1/4 ≤ L₀ p u.r := by linarith only [h₃,e.range.1]
  have hh := e.ends.weights
  have hk : L₀ p u.r - L₀ p u.l = Exterior.slope p * (u.r-u.l) := by unfold L₀; ring
  exact ⟨by linarith only [h₁,hh,mul_le_mul_of_nonneg_left hr e.ends.hp.le],
    by linarith only [h₂,hh,mul_le_mul_of_nonneg_left hl e.ends.hp.le],
    by linarith only [hk,hh,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr e.ends.hs.le),
      mul_le_mul_of_nonneg_right e.slope_bounds.1.le (sub_nonneg.mpr e.order.le)]⟩

end DH5.Infinity.Joined
end
