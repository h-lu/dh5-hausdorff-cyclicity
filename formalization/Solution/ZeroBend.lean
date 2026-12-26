module

public import Solution.SpeedDeriv

/-! ### Strict outward bend at neutral cycles in the zero regime -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart

namespace Compared
variable {p : Params} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} (e : Compared p C u z m)
include e

theorem negligible : 100000000000 * G p u.r ≤ -Left.B p u.out.pos := by
  have hf : Bottom.factor p ≤ 1 := e.joined.floor.trans (e.joined.outlet.small.trans (by norm_num))
  rw [Joined.left_speed,← neg_div,le_div_iff₀ (mul_pos e.joined.pos e.joined.P_pos)]
  apply le_trans _ (e.sharp_bound.trans (mul_le_of_le_one_left e.joined.far.le hf))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e.joined.P_lower.2 e.joined.pos.le)
    (mul_nonneg (by norm_num) e.joined.sharp.le)

theorem upper_deriv_bound (hc : correction p u.r ≤ 4) :
    gp p u.r / P p u.r - 4*G p u.r ≤ deriv (Upper.B p) u.top.pos := by
  have hp : 0 < P p u.r := (by norm_num : (0:ℝ)<1/4).trans_le e.upper_P.1
  have hs : u.top.pos ≠ 0 := (e.joined.estimate.location.2.trans (by norm_num)).ne
  have hd : 0 < Upper.denom p u.r := by
    have hr := e.joined.ends.r_pos
    have hh := e.joined.sharp
    unfold Upper.denom; positivity
  rw [upper_deriv hs hp hd]
  change _ ≤ gp p u.r / P p u.r - G p u.r * correction p u.r
  linarith only [mul_le_mul_of_nonneg_left hc e.joined.sharp.le]

theorem bend_test (hc : correction p u.r ≤ 4)
    (hd : -1 ≤ (changeRate (u.enter p C) u.b - deriv (Upper.B p) u.top.pos) / G p u.r)
    (hs : 99999/100000 ≤ u.speed C / Left.B p u.out.pos)
    (ht : -1/100000 ≤ (changeRate (u.leave C) u.X-deriv (Left.B p) u.out.pos)/Left.B p u.out.pos)
    (hv : 2-1/100000 ≤ bend m u.X) (hf : floquetMultiplier (normalField p) C = 1) :
    positiveBend (normalField p) C := by
  rw [le_div_iff₀ e.joined.sharp] at hd
  rw [le_div_iff_of_neg e.joined.negative] at hs ht
  apply e.neutral e.pos_arrival hf
  rw [Cuts.diff]
  linarith only [e.speed_gap,e.negligible,e.upper_deriv_bound hc,e.joined.left_deriv_bound,hd,hs,ht,
    e.joined.negative,mul_le_mul_of_nonpos_left hv e.joined.speed_bounds.1.le]

end Compared

variable {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts}

theorem Series.neutral (h : Series p C u) :
    ∀ᶠ i in atTop, floquetMultiplier (normalField (p i)) (C i) = 1 →
      positiveBend (normalField (p i)) (C i) := by
  obtain ⟨z,m,hm⟩ := h.compared
  have hb := h.finite_bend (hm.mono fun _ hi => hi.toMiddle)
  have ht := h.small.sqrt
  rw [Real.sqrt_zero] at ht
  filter_upwards [hm,hb.eventually_const_lt (by norm_num : (-1:ℝ)/100000 < 0),
    (correction_lim h).eventually_lt_const (by norm_num : (3:ℝ)<4),
    h.data.limits.2.eventually_const_lt (by norm_num : (-1:ℝ)<0),
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/10000000000000)] with i hi hj hk hl hn
  apply hi.bend_test hk.le hl.le
  · have hh := (abs_le.mp hi.joined.exit.rate.1).1
    unfold Cuts.speed Cuts.leave Cuts.X
    simp only [comp_apply] at hn
    linarith only [hh,hn]
  · have hh := (abs_le.mp hi.joined.exit.rate.2).1
    unfold Cuts.leave Cuts.X
    simp only [comp_apply] at hn
    linarith only [hh,hn]
  linarith only [hj,hi.joined.outlet.s_pos]

theorem Bad.neutral (h : Bad p C) :
    ∀ᶠ i in atTop, floquetMultiplier (normalField (p i)) (C i) = 1 →
      positiveBend (normalField (p i)) (C i) := by
  obtain ⟨_,hu⟩ := h.cuts
  exact hu.neutral

end DH5.Infinity
end
