module

public import Solution.ShotActive

/-! ### Depth and intercept estimates for right-hand launches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k ε B z c d : ℝ} (S : Setup k)

def trail (ε d : ℝ) := 3*Real.exp 2*S.M 1*ε +
  (Real.exp (-1/ε)+2*(4*S.M 1*Real.exp (-1/ε)+2*S.L.tiltSize 1 (S.M 1) d))*Real.exp 2
def slack (B : ℝ) := 8*S.L.h*Real.exp (-(S.L.rate 1/2)*(B-1))*Real.exp 2
def mark (q : Param) (z : ℝ) := intercept (signed 1 S.J.Z) (S.L.land S.J q 1 z)

theorem trail_limit :
    Tendsto (fun z : ℝ × Param => S.trail z.1 z.2.2.2+|intercept 0 z.2.1|)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 center) (𝓝 0) := by
  let f := fun p : (ℝ × Param) × ℝ => 3*Real.exp 2*S.M 1*p.1.1 +
    (p.2+2*(4*S.M 1*p.2+2*S.L.tiltSize 1 (S.M 1) p.1.2.2.2))*Real.exp 2+
    |intercept 0 p.1.2.1|
  have hf : Continuous f := by unfold f intercept tiltSize; fun_prop
  have he : f ((0,center),0) = 0 := by simp [f,center,intercept,tiltSize]
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := small_exp hh eventually_mem_nhdsWithin one_pos
  have hp : Tendsto (fun z : ℝ × Param => (z,Real.exp (-1/z.1)))
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 center) (𝓝 ((0,center),0)) :=
    ((hh.comp tendsto_fst).prodMk_nhds tendsto_snd).prodMk_nhds (ht.comp tendsto_fst)
  have hu := (hf.tendsto _).comp hp
  rw [he] at hu
  exact hu

theorem slack_limit : Tendsto S.slack atTop (𝓝 0) := by
  have hg := S.γ 1 (.inl rfl)
  have ht := (show Tendsto (fun x : ℝ => x-1) atTop atTop from
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1)).mono fun _ hi => by linarith).const_mul_atTop_of_neg
    (neg_neg_of_pos (half_pos hg))
  have hh := ((Real.tendsto_exp_atBot.comp ht).const_mul (8*S.L.h)).mul_const (Real.exp 2)
  rw [mul_zero,zero_mul] at hh
  exact hh

variable {S}
namespace Active
variable (h : S.Active ε (c,ε^2,d))
include h

theorem depth (hb : 1 ≤ B) (hz : z ≤ -B/ε^2) : z ≤ -1/ε := by
  have hp := h.pos
  refine hz.trans ?_
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith only [mul_le_mul_of_nonneg_right (h.small.le.trans hb) hp.le]

theorem mark_est (hb : 1 ≤ B) (hz : z ≤ -B/ε^2) :
    |S.mark (c,ε^2,d) z-intercept 0 c| ≤ S.trail ε d + S.slack B := by
  have hi := h.depth hb hz
  have hp := h.pos
  have hh := S.ramp 1 (.inl rfl)
  have hs := h.ramp 1 (.inl rfl)
  have hM := S.M_pos 1 (.inl rfl)
  have hL := S.positive
  obtain ⟨u,hu⟩ := hh.path hs (hi.trans h.step.le)
  have ht : -1/ε ∈ Icc z S.J.Z := ⟨hi,h.step.le⟩
  have he := hh.end_estimate hs hu ht (by rw [root_right]; exact h.root)
  have ha := hh.track hs h.step.le (hu.part ht)
  rw [root_right] at he ha
  have hg := S.γ 1 (.inl rfl)
  have hd : decay (S.L.rate 1/2*ε^2) z (-1/ε) ≤ Real.exp (-(S.L.rate 1/2)*(B-1)) := by
    rw [decay,Real.exp_le_exp]
    rw [le_div_iff₀ (sq_pos_of_pos hp)] at hz
    have hx : B-1 ≤ ε^2*(-1/ε-z) := by
      rw [show ε^2*(-1/ε-z) = -ε-z*ε^2 by field_simp]
      linarith only [h.small,hz]
    linarith only [mul_le_mul_of_nonneg_left hx hg.le]
  have hw : (S.J.Z- -1/ε)*(3*Real.exp 2*S.M 1*ε^2) ≤ 3*Real.exp 2*S.M 1*ε := by
    convert! mul_le_mul_of_nonneg_right (show S.J.Z- -1/ε ≤ 1/ε by rw [neg_div]; linarith only [S.Z_neg])
      (show 0 ≤ 3*Real.exp 2*S.M 1*ε^2 by positivity) using 1
    field_simp
  dsimp only at ha he
  have hf := mul_le_mul_of_nonneg_left hd hL.le
  unfold mark trail slack
  linarith only [he,hw,mul_le_mul_of_nonneg_right ha (Real.exp_pos 2).le,
    mul_le_mul_of_nonneg_right hf (Real.exp_pos 2).le]

end Active

end DH5.Three.Setup
end
