module

public import Solution.SpeedFloor

/-! ### Terminal errors divided by one and two powers of velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

def fast (b t : ℝ) := b*Real.exp (-t/2)

variable {b T w d u r s : ℝ}

theorem fast_decay (hb : 0 ≤ b) (ht : 0 ≤ T) : fast b T ≤ decay b T :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb

theorem fast_one (hb : 0 ≤ b) (ht : 0 ≤ T) (hw : Real.exp (-T/16) ≤ 128*|w|) :
    fast b T ≤ 128*decay b T * |w| := by
  have hi : Real.exp (-T/2) ≤ Real.exp (-T/4)*Real.exp (-T/16) := by
    rw [← Real.exp_add,Real.exp_le_exp]; linarith
  exact (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hw
    (Real.exp_pos _).le)) hb).trans (by unfold decay; exact le_of_eq (by ring))

theorem fast_two (hb : 0 ≤ b) (ht : 0 ≤ T) (hw : Real.exp (-T/16) ≤ 128*|w|) :
    fast b T ≤ 16384*decay b T * |w|^2 := by
  have hi : Real.exp (-T/2) ≤ Real.exp (-T/4)*Real.exp (-T/16)^2 := by
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith
  exact (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hw 2) (Real.exp_pos _).le)) hb).trans
    (by unfold decay; exact le_of_eq (by ring))

theorem terminal (hb : 0 < b) (hs : b ≤ 1/256) (ht : 0 ≤ T)
    (hw : Real.exp (-T/16) ≤ 128*|w|) (hu : |u-w| ≤ fast b T)
    (hr : |r-s| ≤ fast b T) (hd : |d| ≤ fast b T) :
    |u/w-1| ≤ decay (65536*b) T ∧
    |(r-d/u-s)/w| ≤ decay (65536*b) T := by
  have hw' := abs_pos.mp (pos_of_mul_pos_right ((Real.exp_pos _).trans_le hw) (by norm_num))
  have hw₁ := abs_pos.mpr hw'
  have h₁ := fast_one hb.le ht hw
  have h₂ := fast_two hb.le ht hw
  have h₃ := decay_pos hb T
  have hh : |w| ≤ 2*|u| := by
    have he := mul_le_mul_of_nonneg_right ((decay_le hb.le ht).trans hs) hw₁.le
    linarith only [abs_sub_abs_le_abs_sub w u,abs_sub_comm u w,he,hu,h₁]
  have hp : 0 < |u| := by linarith only [hw₁,hh]
  have hl : |d/u| ≤ 32768*decay b T * |w| := by
    rw [abs_div,div_le_iff₀ hp]
    linarith only [hd,h₂,mul_le_mul_of_nonneg_left hh (mul_pos h₃ hw₁).le]
  rw [decay_mul,show u/w-1 = (u-w)/w by rw [sub_div,div_self hw'],abs_div,abs_div,div_le_iff₀ hw₁,div_le_iff₀ hw₁,
    sub_right_comm]
  constructor
  · linarith only [hu,h₁,mul_pos h₃ hw₁]
  refine (abs_sub _ _).trans ?_
  linarith only [hl,hr,h₁,mul_pos h₃ hw₁]

end DH5.Track
end
