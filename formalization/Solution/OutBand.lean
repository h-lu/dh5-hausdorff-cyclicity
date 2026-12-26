module

public import Solution.OutSource

/-! ### Uniform transverse estimates between the initial cut and the upper sector -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

def tol (ω : ℝ) := ω^2/1000000

structure Band (q : Data) (ω r w : ℝ) : Prop where
  pos : 0 < ω
  tiny : ω ≤ Lane.tiny
  height : w ∈ Icc (ω/2) 4
  bound : ρ r*w ≤ 1+ω*(Real.exp r+1)
  drift : |Lane.P q r| ≤ 3*tol ω
  forcing : |Lane.H q r| ≤ tol ω
  cross : |Q q r-(1+m r)| ≤ 3*tol ω
  pure : |Lane.R q r+m r^2| ≤ tol ω
  linear : |Q q r| ≤ 7
  quadratic : |Lane.R q r| ≤ 2

variable {q : Data} {ω r w : ℝ}

theorem m_exp (r : ℝ) : m r*(1+Real.exp r) = Real.exp r := by
  rw [m_eq,div_mul_cancel₀ _ (add_pos one_pos (Real.exp_pos _)).ne']

namespace Band
variable (e : Band q ω r w)
include e

theorem wp : 0 < w := (half_pos e.pos).trans_le e.height.1

theorem floor : 1/2 ≤ 1+m r-m r^2*w ∧ 19/10*m r ≤ 1+m r-m r^2*w := by
  have he := mul_le_mul_of_nonneg_right e.bound (show 0 ≤ 1/(1+Real.exp r) by positivity)
  rw [ρ,show Real.exp r*m r*w*(1/(1+Real.exp r)) = m r^2*w by
    rw [m_eq]; ring,show (1+ω*(Real.exp r+1))*(1/(1+Real.exp r)) = 1-m r+ω by
      rw [m_eq]; field_simp; ring] at he
  have ht := e.tiny
  unfold Lane.tiny at ht
  rcases le_total (1/3:ℝ) (m r) with h|h
  · constructor <;> linarith only [he,h,ht]
  have h₁ := mul_le_mul_of_nonneg_left h (mp r).le
  have h₂ := mul_le_mul_of_nonneg_left e.height.2 (sq_nonneg (m r))
  constructor <;> linarith only [h₁,h₂,h]

theorem error : |V q r w-w*(1+m r-m r^2*w)| ≤ 31*tol ω := by
  have ht : 0 ≤ tol ω := by unfold tol; positivity
  have hw := e.wp
  have hh := mul_le_mul e.cross e.height.2 hw.le (by positivity)
  have hv := mul_le_mul e.pure (pow_le_pow_left₀ hw.le e.height.2 2) (sq_nonneg _) ht
  rw [← abs_of_pos hw] at hh
  rw [← abs_mul] at hh
  rw [← abs_of_nonneg (sq_nonneg w),← abs_mul] at hv
  unfold V
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp e.drift).1,(abs_le.mp e.drift).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem budget : 100000*tol ω ≤ w^2 ∧ 100000*tol ω ≤ w := by
  have ht := e.tiny
  unfold Lane.tiny at ht
  have hh := pow_le_pow_left₀ (half_pos e.pos).le e.height.1 2
  have hu := mul_le_mul_of_nonneg_left ht e.pos.le
  unfold tol
  constructor <;> linarith only [hh,hu,e.height.1,e.pos,sq_nonneg ω]

theorem lower : w/3 ≤ V q r w ∧ 19/10*m r*w-31*tol ω ≤ V q r w := by
  have hh := (abs_le.mp e.error).1
  exact ⟨by linarith only [hh,e.budget.2,mul_le_mul_of_nonneg_right e.floor.1 e.wp.le,e.wp],
    by linarith only [hh,mul_le_mul_of_nonneg_right e.floor.2 e.wp.le]⟩

theorem speed : 0 < V q r w := lt_of_lt_of_le (div_pos e.wp (by norm_num)) e.lower.1

theorem upper : V q r w ≤ 3*w := by
  linarith only [(abs_le.mp e.error).2,e.budget.2,e.wp,
    mul_le_mul_of_nonneg_right (ml r) e.wp.le,mul_nonneg (sq_nonneg (m r)) (sq_nonneg w)]

theorem slice : 1/4 ≤ (w-Lane.H q r)/V q r w ∧ (w-Lane.H q r)/V q r w ≤ 5 := by
  rw [le_div_iff₀ e.speed,div_le_iff₀ e.speed]
  constructor <;> linarith only [e.upper,e.lower.1,e.budget.2,(abs_le.mp e.forcing).1,
    (abs_le.mp e.forcing).2,e.wp]

theorem vwidth : |Vw q r w| ≤ 23 := by
  rw [Vw]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos e.wp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [e.linear,mul_le_mul e.quadratic e.height.2 e.wp.le (by norm_num)]

end Band

end DH5.Line.Outward
end
