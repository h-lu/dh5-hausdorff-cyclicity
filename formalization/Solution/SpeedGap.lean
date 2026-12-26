module

public import Solution.Paired

/-! ### A positive gap after replacing the linear numerator by P -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Compared

open Chart Exterior

variable {p : Params} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
    (e : Compared p C u z m)
include e

theorem upper_P : 1/4 ≤ P p u.r ∧ P p u.r ≤ 2 := by
  have hh := (e.joined.linear (right_mem_Icc.mpr e.joined.order.le)).2.2
  exact ⟨by linarith only [hh.1,e.joined.range.1],hh.2.trans e.joined.range.2⟩

theorem linear_gap :
    (-G p u.l) < 4*(Exterior.h p u.l u.r)^2*
      (gp p u.r - gp p u.l/Exterior.h p u.l u.r) := by
  have hh := e.joined.ends.hp
  have hp := e.joined.far
  have hb := e.joined.sharp
  have hi := e.joined.weights.2.2
  have hv := e.paired
  simp only [Row.Strict,row] at hv
  have hs := mul_nonneg (mul_nonneg hb.le (sq_nonneg (Exterior.h p u.l u.r)))
    (sub_nonneg.mpr e.joined.ends.hs.le)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr e.joined.order.le)
  rw [show 4*(Exterior.h p u.l u.r)^2*(gp p u.r - gp p u.l/Exterior.h p u.l u.r) =
    4*((Exterior.h p u.l u.r)^2*gp p u.r-Exterior.h p u.l u.r*gp p u.l) by field_simp]
  linarith only [hv,hs,mul_le_mul_of_nonneg_right hi hp.le,
    mul_pos (sub_pos.mpr e.joined.order) hp]

theorem cancellation :
    gp p u.r - gp p u.l / Exterior.h p u.l u.r =
    (gp p u.r / P p u.r - gp p u.l / P p u.l) * (P p u.l*P p u.r/L₀ p u.l) := by
  have hr : 0 < P p u.r := (by norm_num : (0:ℝ) < 1/4).trans_le e.upper_P.1
  have hl := e.joined.P_pos
  have hh := e.joined.ends.sign
  have hk := hh.trans e.joined.ends.linear
  rw [Exterior.h]
  field_simp
  rw [correct,correct]; ring

theorem speed_gap :
    -Left.B p u.out.pos / 4096 < gp p u.r / P p u.r - gp p u.l / P p u.l := by
  let a := gp p u.r/P p u.r-gp p u.l/P p u.l
  let k := P p u.l*P p u.r/L₀ p u.l
  have hr : 0 < P p u.r := (by norm_num : (0:ℝ) < 1/4).trans_le e.upper_P.1
  have hl := e.joined.P_pos
  have hs := e.joined.pos
  have hw := e.joined.ends.sign
  have hp : 0 < k := div_pos (mul_pos hl hr) hw
  have ht : k ≤ 4 := by
    apply (div_le_iff₀ hw).mpr
    linarith only [mul_le_mul e.joined.P_lower.2 e.upper_P.2 hr.le hs.le,
      (e.joined.linear (left_mem_Icc.mpr e.joined.order.le)).1]
  have hg := e.linear_gap
  rw [e.cancellation] at hg
  have ha : 0 < a := pos_of_mul_pos_left
    (pos_of_mul_pos_right (e.joined.far.trans hg) (by positivity)) hp.le
  have hx := mul_le_mul (pow_le_pow_left₀ e.joined.ends.hp.le e.joined.weights.2.1 2)
    ht hp.le (by positivity)
  rw [Joined.left_speed,← neg_div,div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)]
  change -G p u.l < 4*(Exterior.h p u.l u.r)^2*(a*k) at hg
  change _ < a * 4096 * _
  linarith only [hg,mul_le_mul_of_nonneg_left hx ha.le,
    mul_le_mul_of_nonneg_left e.joined.P_lower.1 (mul_nonneg ha.le hs.le),
    mul_pos ha (sq_pos_of_pos hs)]

end DH5.Infinity.Compared
end
