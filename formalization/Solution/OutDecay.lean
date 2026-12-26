module

public import Solution.OutBand

/-! ### Contraction of the transverse equation and the inner boundary barriers -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward.Band

open Lane
variable {q : Data} {ω r w : ℝ} (e : Band q ω r w)
include e

theorem top (hw : w = 4) : F q r w < 0 := by
  rw [F,sub_neg,div_lt_iff₀ e.speed]
  subst w
  linarith only [e.lower.1,e.budget.2,(abs_le.mp e.forcing).1,
    mul_le_mul_of_nonneg_right (lp r) e.speed.le]

theorem bottom (hw : w = ω/2) : 0 < F q r w := by
  have ht := e.tiny
  unfold Lane.tiny at ht
  unfold F
  linarith only [hw,ht,e.slice.1,mul_le_mul_of_nonneg_right (ll r) e.wp.le]

theorem launch (hw : w = ω) :
    1/5 ≤ F q r w ∧ F q r w ≤ (1+5*ω)/(1+m r) := by
  have ht := e.tiny
  unfold Lane.tiny at ht
  unfold F
  refine ⟨by linarith only [hw,ht,e.slice.1,mul_le_mul_of_nonneg_right (ll r) e.wp.le],?_⟩
  apply (sub_le_self _ (mul_nonneg (zero_le_one.trans (lp r)) e.wp.le)).trans
  rw [div_le_div_iff₀ e.speed (add_pos one_pos (mp _))]
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp e.forcing).1 (add_pos one_pos (mp r)).le
  have hm := mul_le_mul_of_nonneg_left (ml r) (show 0 ≤ tol ω by unfold tol; positivity)
  have hq := mul_le_mul_of_nonneg_right (pow_le_one₀ (mp r).le (ml r) (n := 2)) (sq_nonneg w)
  have hv := mul_le_mul_of_nonneg_left e.lower.1 e.wp.le
  rw [← hw]
  linarith only [hh,hm,hq,hv,e.budget.1,(abs_le.mp e.error).1,sq_nonneg w]

theorem controlled : 9/5*m r*w ≤ V q r w := by
  have h₁ := e.lower.1
  have h₂ := e.lower.2
  linarith only [h₁,h₂,e.budget.2,e.wp]

theorem g : -(1:ℝ)/2 ≤ G q r w+l r ∧ G q r w+l r ≤ 1/2 := by
  have he : G q r w+l r =
      (Lane.P q r-Lane.R q r*w^2+Vw q r w*Lane.H q r)/V q r w^2 := by
    have := e.speed
    rw [G,sub_add_cancel]
    field_simp
    unfold V Vw; ring
  have hr := mul_le_mul e.pure (pow_le_pow_left₀ e.wp.le e.height.2 2)
    (sq_nonneg _) (show 0 ≤ tol ω by unfold tol; positivity)
  rw [← abs_of_nonneg (sq_nonneg w),← abs_mul] at hr
  have hh := mul_le_mul e.vwidth e.forcing (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hh
  have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ 9/5*m r*w by
    have := e.wp; have := mp r; positivity) e.controlled 2
  have ht := pow_le_pow_left₀ (div_pos e.wp (by norm_num : (0:ℝ)<3)).le e.lower.1 2
  rw [he,le_div_iff₀ (pow_pos e.speed 2),div_le_iff₀ (pow_pos e.speed 2)]
  constructor <;> linarith only [hs,ht,e.budget.1,sq_nonneg (m r*w),sq_nonneg w,
    (abs_le.mp e.drift).1,(abs_le.mp e.drift).2,(abs_le.mp hr).1,(abs_le.mp hr).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

theorem damping : -3 ≤ G q r w ∧ G q r w ≤ -(1-m r)-1/2 := by
  have hg := e.g
  unfold l at hg
  constructor <;> linarith only [hg.1,hg.2,mp r]

theorem distortion : |G₂ q r w| ≤ 400/ω := by
  have hg : |G q r w+l r| ≤ 1/2 := abs_le.mpr (by rw [← neg_div]; exact e.g)
  have hs := abs_le.mpr (show -(5:ℝ) ≤ (w-Lane.H q r)/V q r w ∧
    (w-Lane.H q r)/V q r w ≤ 5 from ⟨by linarith only [e.slice.1],e.slice.2⟩)
  have h₁ := mul_le_mul e.quadratic hs (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul e.vwidth hg (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁ h₂
  rw [G₂,abs_div,abs_of_pos e.speed,div_le_div_iff₀ e.speed e.pos,abs_mul,
    abs_of_neg (by norm_num : (-2:ℝ)<0)]
  have hh := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  linarith only [mul_le_mul_of_nonneg_right hh e.pos.le,e.height.1,e.lower.1,e.wp]

end DH5.Line.Outward.Band
end
