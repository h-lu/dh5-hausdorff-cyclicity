module

public import Solution.LaneJac

/-! ### Uniform control of the trace gradient -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {q : Data} {u r w : ℝ}
namespace Strip
variable (e : Strip q u tiny r w)
include e

theorem Tr_est :
    |Tr q r w| ≤ 200*tiny ∧ |Tw q r w| ≤ 70 := by
  have hp := zero_lt_one.trans_le (lp r)
  have hw : |Vw q r w*w| ≤ 22*tiny := by
    rw [abs_mul,abs_of_pos e.pos]
    linarith only [mul_le_mul e.width.1 e.slim e.pos.le (by norm_num)]
  have hw' : |Vrw q r w*w| ≤ 26*tiny := by
    rw [abs_mul,abs_of_pos e.pos]
    linarith only [mul_le_mul e.width.2 e.slim e.pos.le (by norm_num)]
  have h₀ : |V q r w+Vw q r w*w| ≤ 43*tiny :=
    (abs_add_le _ _).trans (by linarith only [e.radial.1,hw])
  have h₁ : |Vr q r w+Vrw q r w*w| ≤ 47*tiny :=
    (abs_add_le _ _).trans (by linarith only [e.radial.2.1,hw'])
  constructor
  · apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (dm_range r).1,abs_of_pos hp]
    linarith only [e.radial.2.2,mul_le_mul (dm_range r).2.1 h₀ (abs_nonneg _) zero_le_one,
      mul_le_mul (ll r) h₁ (abs_nonneg _) (by norm_num),show 0 < tiny by norm_num [tiny]]
  have h₂ : |2*Vw q r w + 2*R q r*w| ≤ 26 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos e.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [e.width.1,mul_le_mul (e.basic.R r).1 e.unit e.pos.le (by norm_num)]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_of_pos hp]
  linarith only [e.width.2,mul_le_mul (ll r) h₂ (abs_nonneg _) (by norm_num)]

theorem err_small : err q r w ≤ 6*tiny := by
  have hh := e.basic.pieces r
  have hp := mul_pos e.basic.pos (vp r)
  unfold err
  have h₁ := hh.1.trans e.near
  have h₂ := hh.2.1.trans (pow_le_pow_left₀ hp.le e.near 2)
  linarith only [e.bound,h₁,h₂,e.H.1,e.slim,show 0 < tiny by norm_num [tiny],show tiny^2 ≤ tiny/2 by norm_num [tiny]]

theorem inward (hd : 0 ≤ q.d) (hj : 0 ≤ q.j)
    (hh : 100*|H q r| ≤ q.j*v r^2) :
    err q r w ≤ 3*|q.p|+2*(V q r w-20*W q r w) := by
  have h₁ := (le_abs_self _).trans (e.shrink.trans
    (by norm_num [tiny] : 42*tiny ≤ 1/10))
  have ht : W q r w ≤ -(9/10)*w+|H q r| := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right h₁ e.pos.le,le_abs_self (H q r)]
  rw [err,abs_of_nonneg (mul_nonneg hd (vp r).le),
    abs_of_nonneg (mul_nonneg hj (sq_nonneg (v r))),V,Lane.P]
  linarith only [ht,hh,neg_le_abs q.p,mul_nonneg hd (vp r).le,
    (neg_le_abs _).trans e.linear.1,(neg_le_abs _).trans e.quadratic.1,
    abs_nonneg (H q r),e.pos]

end Strip

end DH5.Line.Lane
end
