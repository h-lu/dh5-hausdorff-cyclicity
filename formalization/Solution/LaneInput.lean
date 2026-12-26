module

public import Solution.LaneSlide

/-! ### Transversality and the initial logarithmic derivative in a thin strip -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def initial (q : Data) (j : ℝ → ℝ) := Plane.initial (law q) j

variable {q : Data} {u r w ω : ℝ} {j : ℝ → ℝ}

theorem input_d (q : Data) (hj : C2 j r) :
    deriv (initial q j) r =
      -(Vr q r (j r)+Vw q r (j r)*deriv j r)*deriv j r-V q r (j r)*dd j r-
        (Wr q r (j r)+Ww q r (j r)*deriv j r) := by
  have hh := (((V_d q (hasDerivAt_id' r) hj.d).neg.mul hj.dd).sub
    (W_d q (hasDerivAt_id' r) hj.d)).deriv
  exact hh.trans (by simp only [Pi.neg_apply,mul_one]; ring)

structure Mouth (q : Data) (j : ℝ → ℝ) (r ω : ℝ) : Prop where
  pos : 0 < ω
  small : ω ≤ tiny
  lower : ω/2 ≤ j r
  upper : j r ≤ 2*ω
  slope : |deriv j r| ≤ ω
  accel : |dd j r| ≤ ω
  offset : |H q r| ≤ ω/100

namespace Mouth
variable (e : Mouth q j r ω) (h : Strip q u tiny r (j r))
include e h

theorem cross : ω/4 ≤ initial q j r ∧ initial q j r ≤ 3*ω := by
  have h₁ : |V q r (j r)*deriv j r| ≤ ω/100 := by
    rw [abs_mul]
    linarith only [mul_le_mul (h.radial.1.trans
      (by norm_num [tiny] : 21*tiny ≤ 1/100)) e.slope (abs_nonneg _) (by norm_num)]
  have h₂ : |l r*V q r (j r)*j r| ≤ ω/100 := by
    rw [abs_mul,abs_of_pos h.pos]
    linarith only [mul_le_mul (h.shrink.trans
      (by norm_num [tiny] : 42*tiny ≤ 1/200)) e.upper h.pos.le (by norm_num)]
  change ω/4 ≤ -V q r (j r)*deriv j r-W q r (j r) ∧
    -V q r (j r)*deriv j r-W q r (j r) ≤ 3*ω
  rw [neg_mul,W]
  constructor <;> linarith only [e.lower,e.upper,e.pos,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp e.offset).1,(abs_le.mp e.offset).2]

theorem positive : 0 < initial q j r :=
  (div_pos e.pos (by norm_num : (0:ℝ)<4)).trans_le (e.cross h).1

theorem turn (hj : C2 j r) :
    |deriv (initial q j) r / initial q j r| ≤ 100 := by
  rw [abs_div,abs_of_pos (e.positive h),div_le_iff₀ (e.positive h),input_d q hj]
  have h₁ : |Vr q r (j r)+Vw q r (j r)*deriv j r| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh := mul_le_mul h.width.1 (e.slope.trans e.small) (abs_nonneg _) (by norm_num)
    exact add_le_add h.radial.2.1 hh |>.trans (by norm_num [tiny])
  have h₂ : |Wr q r (j r)| ≤ ω := by
    have h₀ : |-dm r*V q r (j r)+l r*Vr q r (j r)| ≤ 1/4 := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_neg,abs_of_nonneg (dm_range _).1,abs_mul,
        abs_of_pos (zero_lt_one.trans_le (lp _))]
      exact (add_le_add (mul_le_mul (dm_range r).2.1 h.radial.1 (abs_nonneg _) zero_le_one)
        (mul_le_mul (ll r) h.radial.2.1 (abs_nonneg _) (by norm_num))).trans (by norm_num [tiny])
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos h.pos]
    linarith only [mul_le_mul h₀ e.upper h.pos.le (by norm_num),H1 q r,e.offset,e.pos]
  have h₃ : |Ww q r (j r)| ≤ 2 := by
    have he := h.jac.1
    unfold tiny at he
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans
  rw [abs_mul,abs_neg,abs_mul (V _ _ _),abs_mul (Ww _ _ _)]
  linarith only [mul_le_mul h₁ e.slope (abs_nonneg _) zero_le_one,
    mul_le_mul (h.radial.1.trans (by norm_num [tiny] : 21*tiny ≤ 1)) e.accel (abs_nonneg _)
      zero_le_one,h₂,mul_le_mul h₃ e.slope (abs_nonneg _) (by norm_num),e.pos,(e.cross h).1]
end Mouth

end DH5.Line.Lane
end
