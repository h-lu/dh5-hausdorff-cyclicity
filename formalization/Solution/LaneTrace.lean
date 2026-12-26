module

public import Solution.LaneGain

/-! ### Subtracting the trace on the invariant axis -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {q : Data} {u r w : ℝ}

theorem P_diff (q : Data) (r : ℝ) : |P q r-q.p| ≤ offset q r := by
  rw [P,show q.p+q.d*v r+q.j*v r^2-q.p = q.d*v r+q.j*v r^2 by ring]
  exact abs_add_le _ _

theorem P₁_bound (q : Data) (r : ℝ) : |P₁ q r| ≤ 2*offset q r := by
  rw [P₁,mul_assoc]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2),offset]
  linarith only [abs_nonneg (q.d*v r)]

theorem P₂_bound (q : Data) (r : ℝ) : |P₂ q r| ≤ 4*offset q r := by
  rw [P₂,mul_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ)<4),offset]
  linarith only [abs_nonneg (q.d*v r)]

namespace Strip
variable (e : Strip q u tiny r w)
include e

theorem trace_err : |(law q).trace r w-(law q).trace r 0| ≤ 50*w ∧
    |Tr q r w-Tr q r 0| ≤ 100*dm r*w := by
  have hh := dm_range r
  have hx := e.basic.Q r
  have hy := e.basic.R r
  have hw : |V q r w-Lane.P q r+Vw q r w*w| ≤ 20*w := by
    have ha : |V q r w-Lane.P q r| ≤ 9*w := by
      rw [V,add_right_comm,add_sub_right_comm,add_sub_cancel_left]
      exact (abs_add_le _ _).trans (by linarith only [e.linear.1,e.quadratic.1])
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos e.pos]
    linarith only [ha,mul_le_mul_of_nonneg_right e.width.1 e.pos.le]
  have h₁ : |l r| ≤ 2 := by rw [abs_of_pos (zero_lt_one.trans_le (lp r))]; exact ll r
  have hp := mul_nonneg hh.1 e.pos.le
  have hg := mul_le_mul h₁ hw (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hg
  constructor
  · have he : (law q).trace r w-(law q).trace r 0 =
        -(Vr q r w-P₁ q r)+l r*(V q r w-Lane.P q r+Vw q r w*w) := by
      change -Vr q r w+Ww q r w-(-Vr q r 0+Ww q r 0) = _
      unfold Ww Vr V; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith only [hg,e.vr_err,mul_le_mul_of_nonneg_right hh.2.1 e.pos.le,e.pos]
  have ha : |Vrr q r w-P₂ q r| ≤ 13*dm r*w := by
    rw [Vrr,add_right_comm,add_sub_right_comm,add_sub_cancel_left]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos e.pos,abs_of_nonneg (sq_nonneg w)]
    linarith only [mul_le_mul_of_nonneg_right hx.2.2 e.pos.le,
      mul_le_mul hy.2.2 (sq_le e.pos.le e.unit) (sq_nonneg _) (by have := hh.1; positivity)]
  have hb : |Vrw q r w| ≤ 13*dm r := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos e.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hx.2.1,mul_le_mul hy.2.1 e.unit e.pos.le (by have := hh.1; positivity)]
  have hc : |Vr q r w-P₁ q r+Vrw q r w*w| ≤ 22*dm r*w := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos e.pos]
    linarith only [e.vr_err,mul_le_mul_of_nonneg_right hb e.pos.le]
  have he : Tr q r w-Tr q r 0 = -(Vrr q r w-P₂ q r)-
      dm r*(V q r w-Lane.P q r+Vw q r w*w)+l r*(Vr q r w-P₁ q r+Vrw q r w*w) := by
    unfold Tr Vr Vrr V; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_neg,abs_mul (dm _),abs_of_nonneg hh.1,abs_mul (l _)]
  linarith only [ha,mul_le_mul_of_nonneg_left hw hh.1,
    mul_le_mul h₁ hc (abs_nonneg _) (by norm_num),hp]

theorem tr_est : |Tr q r w| ≤ 120*span q r := by
  have hp : |Lane.P q r| ≤ 1 := e.P.1.trans (by norm_num [tiny])
  have ht : |Tr q r 0| ≤ 8*offset q r+dm r := by
    rw [Tr,Vrr,V,Vr]
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_neg,abs_mul,abs_of_nonneg (dm_range r).1,abs_mul,abs_of_pos
      (zero_lt_one.trans_le (lp r))]
    linarith only [P₂_bound q r,mul_le_mul_of_nonneg_left hp (dm_range r).1,
      mul_le_mul (ll r) (P₁_bound q r) (abs_nonneg _) (by norm_num)]
  change _ ≤ 120*(θ r+offset q r)
  linarith only [abs_sub_abs_le_abs_sub (Tr q r w) (Tr q r 0),ht,e.trace_err.2,
    mul_le_of_le_one_right (dm_range r).1 e.unit,DM r,θp r,off_nn q r]

end Strip

end DH5.Line.Lane
end
