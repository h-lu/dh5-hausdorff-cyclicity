module

public import Solution.LaneGrowth

/-! ### Decay estimates with explicit dependence on the launch position -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {q : Data} {u r w : ℝ}
namespace Strip
variable (e : Strip q u tiny r w)
include e

theorem vr_err :
    |Vr q r w-P₁ q r| ≤ 9*dm r*w := by
  have h := e.basic.Q r
  have k := e.basic.R r
  rw [Vr,show P₁ q r+Q₁ q r*w+R₁ q r*w^2-P₁ q r = Q₁ q r*w+R₁ q r*w^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos e.pos,abs_of_nonneg (sq_nonneg w)]
  linarith only [mul_le_mul_of_nonneg_right h.2.1 e.pos.le,
    mul_le_mul k.2.1 (sq_le e.pos.le e.unit) (sq_nonneg _) (by have := (dm_range r).1; positivity)]

theorem wr_err :
    |Wr q r w| ≤ 5*span q r*w+3*|H q r| := by
  have h₁ : |Vr q r w| ≤ 2*offset q r + 9*dm r*w := by
    have h₀ : |P₁ q r| ≤ 2*offset q r := by
      rw [P₁,mul_assoc]
      apply (abs_sub _ _).trans
      rw [abs_neg,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2),offset]
      linarith only [abs_nonneg (q.d*v r)]
    linarith only [e.vr_err,abs_sub_abs_le_abs_sub (Vr q r w) (P₁ q r),h₀]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (H1 _ _)
  rw [abs_mul,abs_of_pos e.pos]
  apply mul_le_mul_of_nonneg_right _ e.pos.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (dm_range _).1,abs_mul,abs_of_pos (zero_lt_one.trans_le (lp _))]
  change _ ≤ 5*(θ r+offset q r)
  have h₂ := mul_le_mul (DM r) e.radial.1 (abs_nonneg _) (θp _).le
  have h₃ := mul_le_mul_of_nonneg_left e.slim (dm_range r).1
  unfold tiny at h₂ h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (ll r) (abs_nonneg (Vr q r w)),
    DM r,θp r,show 0 ≤ offset q r by unfold offset; positivity]

theorem vw_err : |Vw q r w-q.B| ≤ 5*θ r+4*w := by
  have h₁ : |Q q r-q.B| ≤ 5*θ r := by
    rw [Q,show q.f+(q.B-q.f)*m r-q.B = (q.f-q.B)*(1-m r) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr (ml _))]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith only [e.basic.f,e.basic.B]))
      (trange r) (sub_nonneg.mpr (ml _)) (by norm_num)
  rw [Vw,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add h₁
  rw [abs_mul,abs_mul,abs_of_pos e.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ e.pos.le
  linarith only [(e.basic.R r).1]
end Strip

namespace Narrow
variable {q : Data} {u T t ω : ℝ} {r w : ℝ → ℝ} (e : Narrow q u T r w ω)
include e

theorem radial_err (ht : t ∈ Icc 0 T) :
    Env t (Vr q (r t) (w t)-P₁ q (r t)) (27*ω*θ (r 0)) (-0.79) := by
  have h := ((e.dm ht).mul (e.height ht)).scale (by norm_num : (0:ℝ)≤9)
  have hh := h.weaken ht.1 (show 9*(θ (r 0)*(3*ω)) ≤ 27*ω*θ (r 0) by exact le_of_eq (by ring))
    (by norm_num : (0.001:ℝ)+ -0.8 ≤ -0.79)
  exact le_trans (e.strip _ ht).vr_err (by rw [mul_assoc]; exact hh.le)

theorem wr (ht : t ∈ Icc 0 T) :
    Env t (Wr q (r t) (w t)) (18*ω*span q (r 0)) (-0.79) := by
  have h := ((e.span_bound ht).mul (e.height ht)).scale (by norm_num : (0:ℝ) ≤ 5)
  have h₁ := h.rate ht.1 (by norm_num : (0.002:ℝ)+ -0.8 ≤ -0.79)
  have h₂ := ((e.htiny ht).scale (by norm_num : (0:ℝ) ≤ 3)).rate ht.1
    (by norm_num : (-0.89:ℝ) ≤ -0.79)
  have hh := (e.strip _ ht).wr_err
  rw [mul_assoc (5:ℝ),← abs_of_pos (by norm_num : (0:ℝ)<3),← abs_mul (3:ℝ)] at hh
  have hu := hh.trans (add_le_add h₁.le h₂)
  rw [← add_mul] at hu
  apply Env.raise (show Env _ _ _ _ from hu)
  change 5*((θ (r 0)+offset q (r 0))*(3*ω))+3*(ω*offset q (r 0)) ≤
    18*ω*(θ (r 0)+offset q (r 0))
  linarith only [mul_pos e.pos (θp (r 0))]

end Narrow

end DH5.Line.Lane
end
