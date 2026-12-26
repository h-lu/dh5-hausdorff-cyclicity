module

public import Solution.LaneSharp

/-! ### The second side jet grows more slowly than every positive exponential -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

namespace Trip
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}
variable (e : Trip l p c Γ (-1) K ω j x d g) (s : Core.Series l p c Γ b a H z k)
    (hs : 0 < a-b*(-K)+z (-K))
    (hS : Core.Saddle b a H)
include e s hS
include hs

theorem mild {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, |bend (g i) (x i)| ≤ Real.exp (δ*(d i).T) := by
  have hk : 1 < K^2 := one_lt_pow₀ (by linarith only [e.wide]) (by decide)
  let D := (a-b*(-K)+z (-K))/K^2
  have hd : 0 < D := div_pos hs (by linarith only [hk])
  have hv : Tendsto (fun i => speed (cfg p c (-1) i) (d i)) l (𝓝 D) := by
    simpa only [neg_one_mul,D] using e.speed_limit s
  let B := max 100 (2/D)
  have hb : 100 ≤ B := le_max_left _ _
  have hB : 0 < B := by linarith only [hb]
  have hD : 2 ≤ B*D := (div_le_iff₀ hd).mp (le_max_right _ _)
  let J := max 1 (44/δ)
  have hj : 1 ≤ J := le_max_left _ _
  have hJ := zero_lt_one.trans_le hj
  have h₁ : 11/J ≤ δ/4 := (div_le_iff₀ hJ).mpr (by
    linarith only [(div_le_iff₀ hδ).mp (show 44/δ ≤ J from le_max_right _ _)])
  let F := 20+4*J
  have hF : 0 < F := by unfold F; positivity
  let η := δ/4/F
  have hp : 0 < η := by unfold η; positivity
  have h₂ : F*η = δ/4 := mul_div_cancel₀ _ hF.ne'
  have ht := e.long.time.const_mul_atTop (show 0 < δ/2 by positivity)
  let R := 2*(14*B+100)/δ
  have hR : R*δ = 2*(14*B+100) := div_mul_cancel₀ _ hδ.ne'
  filter_upwards [e.slide,e.mouth,e.input_bounds,e.coarse s (by simpa using hs),
    e.toll_bound s hS hp,hv.eventually_const_lt (half_lt_self hd),
    e.factor_limit.eventually_const_lt hk,e.long.time.eventually (eventually_ge_atTop 1),
    ht.eventually (Core.power_exp (R*(2+J^2)) 1)] with i hi hm hi' hc hu hv' hf hT he
  obtain ⟨U,hu',hu''⟩ := hu
  let T := (d i).T
  have ht' : 0 < T := hi.arc.duration
  have ha : 11/J*T+(20+4*J)*cost (d i) U ≤ δ/2*T := by
    change 11/J*T+F*cost (d i) U ≤ _
    apply (add_le_add (mul_le_mul_of_nonneg_right h₁ ht'.le)
      (mul_le_mul_of_nonneg_left hu'' hF.le)).trans
    rw [← mul_assoc F,h₂]
    change δ/4*T+δ/4*T ≤ δ/2*T
    linarith
  have h₃ : 1 ≤ B*speed (cfg p c (-1) i) (d i) := by
    linarith only [hD,mul_le_mul_of_nonneg_left hv'.le hB.le]
  apply (hi.unnormalized hf.le hc hj hu' hb hi'.2.2
    (hm.slope.trans (hm.small.trans (by norm_num [tiny]))) h₃ ha (by positivity)).trans
  change R*(2+J^2)*(δ/2*T)^1 ≤ Real.exp (δ/2*T) at he
  change (14*B+100*T)*((2+J^2)*Real.exp (δ/2*T)) ≤ Real.exp (δ*T)
  rw [show δ*T = δ/2*T+δ/2*T by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply le_trans _ he
  rw [pow_one,show R*(2+J^2)*(δ/2*T) = R*δ/2*T*(2+J^2) by ring,hR]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change 1 ≤ T at hT
  linarith only [le_mul_of_one_le_right hB.le hT]

end Trip

end DH5.Line.Lane
end
