module

public import Solution.BoundedRoof

/-! ### Bounds for the Jacobian and the derivatives of its trace -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def err (q : Data) (r w : ℝ) :=
  |q.p|+|q.d*v r|+|q.j*v r^2|+w+|H q r|

variable {q : Data} {u r w : ℝ}

theorem H1 (q : Data) (r : ℝ) : |H₁ q r| ≤ 3*|H q r| := by
  have := vp r
  rw [H₁,H,abs_mul,abs_mul,abs_neg,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 2+3*v r),abs_of_pos (by positivity : 0 < 1+v r)]
  linarith only [mul_nonneg (abs_nonneg q.h) (abs_nonneg (v r^2))]

namespace Strip
variable (e : Strip q u tiny r w)
include e

theorem transport :
    |V q r w| ≤ 10*err q r w ∧ |Vr q r w| ≤ 10*err q r w ∧
    |Ww q r w+1| ≤ 42*err q r w ∧ |Wr q r w| ≤ 4*err q r w := by
  let D := err q r w
  have hw : w+|H q r| ≤ D := by
    unfold D err
    linarith only [abs_nonneg q.p,abs_nonneg (q.d*v r),abs_nonneg (q.j*v r^2)]
  have hv : |V q r w| ≤ 10*err q r w := by
    have hp : |Lane.P q r| ≤ |q.p|+|q.d*v r|+|q.j*v r^2| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    unfold err
    linarith only [e.linear.1,e.quadratic.1,hp,e.pos,abs_nonneg q.p,
      abs_nonneg (q.d*v r),abs_nonneg (q.j*v r^2),abs_nonneg (H q r)]
  refine ⟨hv,?_,?_,?_⟩
  · have hp : |P₁ q r| ≤ |q.d*v r|+2*|q.j*v r^2| := by
      rw [P₁,mul_assoc]
      apply (abs_sub _ _).trans
      rw [abs_neg,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    unfold err
    linarith only [e.linear.2.1,e.quadratic.2.1,hp,e.pos,abs_nonneg q.p,
      abs_nonneg (q.d*v r),abs_nonneg (q.j*v r^2),abs_nonneg (H q r)]
  · rw [Ww,neg_add_cancel_comm,abs_mul,abs_of_pos (zero_lt_one.trans_le (lp r))]
    apply (mul_le_mul_of_nonneg_right (ll _) (abs_nonneg _)).trans
    have hh := abs_add_le (V q r w) (Vw q r w*w)
    rw [abs_mul,abs_of_pos e.pos] at hh
    linarith only [hv,hh,hw,mul_le_mul_of_nonneg_right e.width.1 e.pos.le,abs_nonneg (H q r)]
  unfold Wr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos e.pos]
  have hh := abs_add_le (-dm r*V q r w) (l r*Vr q r w)
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (dm_range r).1,abs_of_pos
    (zero_lt_one.trans_le (lp r))] at hh
  have h₁ : |-dm r*V q r w+l r*Vr q r w| ≤ 63*tiny := by
    linarith only [hh,mul_le_mul (ll r) e.radial.2.1 (abs_nonneg _) (by norm_num),
      mul_le_mul (dm_range r).2.1 e.radial.1 (abs_nonneg _) zero_le_one]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans (by norm_num [tiny] :
    63*tiny ≤ 1)) e.pos.le,H1 q r,hw,e.pos,abs_nonneg (H q r)]

theorem jac : |Ww q r w+1| ≤ 131*tiny ∧ |Wr q r w| ≤ 130*tiny^2 := by
  have h₁ := e.trace
  change |-Vr q r w+Ww q r w+1| ≤ _ at h₁
  constructor
  · rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp e.radial.2.1).1,(abs_le.mp e.radial.2.1).2]
  unfold Wr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos e.pos]
  have hh := abs_add_le (-dm r*V q r w) (l r*Vr q r w)
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (dm_range r).1,abs_of_pos
    (zero_lt_one.trans_le (lp r))] at hh
  have h₂ : |-dm r*V q r w+l r*Vr q r w| ≤ 63*tiny := by
    linarith only [hh,mul_le_mul (ll r) e.radial.2.1 (abs_nonneg _) (by norm_num),
      mul_le_mul (dm_range r).2.1 e.radial.1 (abs_nonneg _) zero_le_one]
  linarith only [mul_le_mul h₂ e.slim e.pos.le (by norm_num [tiny]),e.H.2,sq_nonneg tiny]

end Strip

end DH5.Line.Lane
end
