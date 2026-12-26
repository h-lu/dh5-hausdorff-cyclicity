module

public import Solution.ShotWindow

/-! ### A uniform polynomial cost for varying the physical angle -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law

variable {k B ε c d z : ℝ} (S : Setup k)

def tiltCost (j : ℝ) :=
  S.K j*(4*S.M j*(S.U*Real.exp 2)+4*S.M j/S.L.rate j)+S.K j

def cost := S.tiltCost 1+S.tiltCost (-1)+2*S.V

variable {S}

namespace Window
variable (h : S.Window B ε c d) (g : S.Window B ε c 0)
include h

theorem side_cost {j y w : ℝ} (hj : sense j) (hy : y ≤ S.J.Z) (hw : w ≤ S.J.Z)
    (hh : |y-w| ≤ S.U*|d| / ε^2*Real.exp 2)
    (hp : S.L.land S.J (c,ε^2,d) j y ∈ sectionSet S.J S.r j)
    (hq : S.L.land S.J (c,ε^2,0) j w ∈ sectionSet S.J S.r j) :
    |S.L.foot S.J (c,ε^2,d) j y - S.L.foot S.J (c,ε^2,0) j w| ≤ S.tiltCost j*(|d|/ε^2) := by
  have he := h.pos
  have hm := S.M_pos j hj
  have hk := S.K_pos j hj
  have hr := S.γ j hj
  have ht : |d| ≤ |d|/ε^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos he)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ he.le h.small.le)
  have hu := (S.ramp j hj).change (h.ramp j hj) hy hw
  refine ((h.regular j hj).tilt hq hp).trans ?_
  have hs : |S.L.land S.J (c,ε^2,d) j y-S.L.land S.J (c,ε^2,0) j w| ≤
      (4*S.M j*(S.U*Real.exp 2)+4*S.M j/S.L.rate j)*(|d|/ε^2) := by
    refine hu.trans ?_
    rw [tiltSize,add_mul]
    apply add_le_add
    · convert! mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*S.M j by positivity) using 1
      ring
    convert! mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*S.M j/S.L.rate j by positivity) using 1
    ring
  unfold tiltCost
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hs hk.le) (mul_le_mul_of_nonneg_left ht hk.le)

include g
theorem stable (hz : z ≤ -B/ε^2) :
    |S.L.gap S.J (c,ε^2,d) z - S.L.gap S.J (c,ε^2,0) z| ≤ S.cost*(|d|/ε^2) := by
  have he := h.pos
  have hu := S.U_pos
  have hv := S.V_pos
  have h₁ := h.side_cost (.inl rfl : sense 1)
    ((h.toActive.depth h.big.le hz).trans h.step.le) ((g.toActive.depth g.big.le hz).trans g.step.le)
    (by rw [sub_self,abs_zero]; positivity) (by simpa using h.right_end hz) (by simpa using g.right_end hz)
  have h₂ := h.side_cost (.inr rfl : sense (-1)) (h.left_start hz).le (g.left_start hz).le
    (h.roof_info hz).2.2 (by simpa using h.left_end hz) (by simpa using g.left_end hz)
  have ht := S.low.tilt h.low (h.incoming hz) (g.incoming hz)
  have hs : |d| ≤ |d|/ε^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos he)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ he.le h.small.le)
  rw [Law.gap,Law.gap,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  unfold cost
  dsimp only [enter] at ht ⊢
  linarith only [h₁,h₂,ht,mul_le_mul_of_nonneg_left hs hv.le]

end Window

end DH5.Three.Setup
end
