module

public import Solution.LaunchDistance

/-! ### Strict exponential separation before and after finite contraction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c : ℝ} (S : Setup k)

def reserve (B : ℝ) := (1/S.K 1)*(S.L.h/4)*Real.exp (-(2*S.L.rate 1)*B)
def gain := (1/S.K (-1))*(S.L.h/4)*Real.exp (-(2*S.L.rate (-1))*(4*S.U))
def loss := S.K 1*(4*S.L.h)*Real.exp (-(S.L.rate 1/2)*S.J.Z)

theorem reserve_pos (B : ℝ) : 0 < S.reserve B := by
  have := S.K_pos 1 (.inl rfl)
  have := S.positive
  unfold reserve
  positivity

theorem gain_pos : 0 < S.gain := by
  have := S.K_pos (-1) (.inr rfl)
  have := S.positive
  unfold gain
  positivity

theorem dominates {x y r w : ℝ} (hxy : x < y) (hr : 0 < r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), w*Real.exp (-y/e) < r*Real.exp (-x/e) := by
  have ht := (flat (sub_pos.mpr hxy) 0).const_mul w
  simp only [pow_zero,div_one,mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hr] with e he
  rw [show Real.exp (-y/e) = Real.exp (-(y-x)/e)*Real.exp (-x/e) by
    rw [← Real.exp_add]; congr 1; ring,← mul_assoc]
  exact mul_lt_mul_of_pos_right he (Real.exp_pos _)

structure Precise (B ε : ℝ) : Prop extends S.Spaced B ε where
  loss_small : S.loss*Real.exp (-(S.L.rate 1/2*S.A)/ε) < S.bias ε
  gain_big : 6*S.bias ε < S.gain*Real.exp (-(2*S.L.rate (-1)*S.A+S.κ*Real.pi)/ε)
  output : 2*lowErr S.J S.V ε < S.reserve B/4
  size : 2*S.bias ε < S.reserve B/4

theorem precise (B : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), S.Precise B ε := by
  have hr := S.margin.below.trans (S.margin.right S.L rfl rfl)
  have hl := S.margin.left S.L rfl rfl
  rw [add_comm] at hl
  have hs := (lowErr_limit S.V S.low.positive).const_mul (2:ℝ)
  have ht := S.bias_zero.const_mul (2:ℝ)
  rw [mul_zero] at hs ht
  have hm : 0 < S.reserve B/4 := by linarith only [S.reserve_pos B]
  filter_upwards [S.spaced B,dominates (w := S.loss) hr one_pos,
    dominates (w := 6) hl S.gain_pos,hs.eventually_lt_const hm,ht.eventually_lt_const hm]
    with ε hε h₁ h₂ h₃ h₄
  exact ⟨hε,by rwa [one_mul] at h₁,h₂,h₃,h₄⟩

end DH5.Three.Setup
end
