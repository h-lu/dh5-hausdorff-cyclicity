module

public import Solution.LaneBounds

/-! ### Velocity estimates on a thin strip along either half of the line -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

structure Thin (q : Data) (u η r : ℝ) : Prop where
  basic : Small q u
  near : u*v r ≤ η
  bound : |q.p| ≤ η
  size : η ≤ 1/1000000

structure Strip (q : Data) (u η r w : ℝ) : Prop extends Thin q u η r where
  pos : 0 < w
  slim : w ≤ 2*η

variable {q : Data} {u η r w : ℝ}

namespace Thin
variable (e : Thin q u η r)
include e

theorem eta : 0 < η := (mul_pos e.basic.pos (vp _)).trans_le e.near

theorem H : |Lane.H q r| ≤ η^2 ∧ |H₁ q r| ≤ 3*η^2 :=
  e.basic.inhom e.near (e.size.trans (by norm_num))

theorem P : |Lane.P q r| ≤ 3*η ∧ |P₁ q r| ≤ 3*η ∧ |P₂ q r| ≤ 5*η := by
  obtain ⟨hh,ht⟩ := e.basic.drift e.near (e.size.trans (by norm_num))
  exact ⟨by linarith only [hh,e.bound],ht⟩

theorem higher {s : ℝ} (hs : r ≤ s) : Thin q u η s := by
  exact ⟨e.basic,(mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hs)) e.basic.pos.le).trans e.near,e.bound,e.size⟩

end Thin

namespace Strip
variable (e : Strip q u η r w)
include e

theorem unit : w ≤ 1 := by linarith only [e.slim,e.size]

theorem linear : |Q q r*w| ≤ 7*w ∧ |Q₁ q r*w| ≤ 5*w ∧ |Q₂ q r*w| ≤ 5*w := by
  obtain ⟨h₁,h₂,h₃⟩ := e.basic.Q r
  have hv := mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 5) (dm_range r).2.1
  simp only [abs_mul,abs_of_pos e.pos]
  exact ⟨mul_le_mul_of_nonneg_right h₁ e.pos.le,
    mul_le_mul_of_nonneg_right (h₂.trans hv) e.pos.le,
    mul_le_mul_of_nonneg_right (h₃.trans hv) e.pos.le⟩

theorem quadratic : |R q r*w^2| ≤ 2*w ∧ |R₁ q r*w^2| ≤ 4*w ∧ |R₂ q r*w^2| ≤ 8*w := by
  obtain ⟨h₁,h₂,h₃⟩ := e.basic.R r
  have hv := (dm_range r).2.1
  have hw := sq_le e.pos.le e.unit
  simp only [abs_mul,abs_of_nonneg (sq_nonneg w)]
  exact ⟨mul_le_mul h₁ hw (sq_nonneg _) (by norm_num),
    mul_le_mul (h₂.trans (mul_le_of_le_one_right (by norm_num) hv)) hw (sq_nonneg _) (by norm_num),
    mul_le_mul (h₃.trans (mul_le_of_le_one_right (by norm_num) hv)) hw (sq_nonneg _) (by norm_num)⟩

theorem radial :
    |V q r w| ≤ 21*η ∧ |Vr q r w| ≤ 21*η ∧ |Vrr q r w| ≤ 31*η := by
  obtain ⟨h₁,h₂,h₃⟩ := e.P
  obtain ⟨h₄,h₅,h₆⟩ := e.linear
  obtain ⟨h₇,h₈,h₉⟩ := e.quadratic
  refine ⟨?_,?_,?_⟩ <;> apply (abs_add_le _ _).trans <;>
    apply (add_le_add_left (abs_add_le _ _) _).trans <;>
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,e.slim]

theorem width : |Vw q r w| ≤ 11 ∧ |Vrw q r w| ≤ 13 := by
  obtain ⟨h₁,h₂,_⟩ := e.basic.Q r
  obtain ⟨h₃,h₄,_⟩ := e.basic.R r
  have hh := (dm_range r).2.1
  constructor <;> apply (abs_add_le _ _).trans <;>
    rw [abs_mul,abs_mul,abs_of_pos e.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  · linarith only [h₁,mul_le_mul h₃ e.unit e.pos.le (by norm_num)]
  have hr : |R₁ q r| ≤ 4 := by linarith only [h₄,hh]
  linarith only [h₂,hh,mul_le_mul hr e.unit e.pos.le (by norm_num)]

theorem shrink : |l r*V q r w| ≤ 42*η := by
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le (lp r))]
  linarith only [mul_le_mul (ll r) e.radial.1 (abs_nonneg _) (by norm_num)]

theorem release : W q r w ≤ -w/2+η^2 := by
  have ht := (le_abs_self _).trans (e.shrink.trans
    (by linarith only [e.size] : 42*η ≤ 1/2))
  unfold W
  linarith only [mul_le_mul_of_nonneg_right ht e.pos.le,(le_abs_self _).trans e.H.1]

theorem trace : |(law q).trace r w+1| ≤ 110*η := by
  change |-Vr q r w+Ww q r w+1| ≤ _
  rw [Ww,show -Vr q r w+(-1+l r*(V q r w+Vw q r w*w))+1 =
    -Vr q r w+l r*V q r w+l r*Vw q r w*w by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_neg,abs_mul (l r*Vw q r w),abs_mul (l r) (Vw q r w),abs_of_pos e.pos,
    abs_of_pos (zero_lt_one.trans_le (lp r))]
  have hh := mul_le_mul (ll r) e.width.1 (abs_nonneg _) (by norm_num)
  linarith only [e.radial.2.1,e.shrink,mul_le_mul_of_nonneg_right hh e.pos.le,e.slim,e.eta]

end Strip

end DH5.Line.Lane
end
