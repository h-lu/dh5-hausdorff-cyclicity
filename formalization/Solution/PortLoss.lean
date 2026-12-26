module

public import Solution.Roof

/-! ### Loss uniform in the size of the starting height -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane Scalar
variable {p : Params} {c a b ω K : ℝ} {Γ : Orbit}
variable (e : Run p c Γ ω a b) (h : End p c ω b K)
include e h

theorem loss_fixed {δ : ℝ} (hd : ω ≤ δ) (hr : m b ≤ 1-40*δ) (ha : graph p c Γ a = ω) :
    F (coeff p c 1) a ω*gain p c Γ a b/jump p c ω b ≤ 1-δ := by
  have hs := e.band _ (left_mem_Icc.mpr e.span.le)
  rw [ha] at hs
  have hp := hs.pos
  have hv : m a ≤ m b := by
    rw [m,m,← one_div,← one_div]
    exact one_div_le_one_div_of_le (add_pos one_pos (vp _))
      (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg e.span.le)))
  have h₀ : m a/(1+m a) ≤ 1/2-10*δ := by
    rw [div_le_iff₀ (add_pos one_pos (mp a))]
    linarith only [hr,hv,mul_le_mul_of_nonneg_left (ml a) (hp.le.trans hd)]
  have h₁ := mul_le_mul_of_nonneg_right (hs.launch rfl).2 (mp a).le
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₁
  have h₂ : F (coeff p c 1) a ω*m a ≤ 1/2-7*δ := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 1+5*ω),mul_nonneg hp.le (hp.le.trans hd),hp,hd]
  rw [div_le_iff₀ (jump_p e h)]
  apply le_of_mul_le_mul_left _ (mp b)
  have hf : 0 < F (coeff p c 1) a ω := by linarith only [(hs.launch rfl).1]
  unfold gain
  linarith only [h₂,mul_le_mul_of_nonneg_left e.estimates.2.1 hf.le,
    mul_le_mul_of_nonneg_left h.high (by linarith only [mp b,hr] : 0 ≤ 1-δ),mul_nonneg hp.le (hp.le.trans hd),hp,hd]

theorem constant_fixed {δ : ℝ} (hd : ω ≤ δ) (hr : m b ≤ 1-40*δ) (ha : graph p c Γ a = ω) :
    ∃ τ, Route (normalField p) (base p c ω) (sloped p c ω) a τ ∧ τ a = b ∧
      Real.exp ((b-a)*(-3))/(5*K) ≤ deriv τ a ∧ deriv τ a ≤ 1-δ ∧
      |bend τ a| ≤ allowance K ω := by
  obtain ⟨τ,ht⟩ := e.constant ha (jump_p e h)
  have hg := amp_gain e h
  have hb := e.band _ (left_mem_Icc.mpr e.span.le)
  rw [ha] at hb
  have hf := hb.launch rfl
  have hp := hb.pos
  have hu := hb.tiny
  unfold Lane.tiny at hu
  have h₁ : 0 < K := zero_lt_one.trans_le h.large
  have h₂ : Real.exp ((b-a)*(-3))/(5*K) ≤ F (coeff p c 1) a ω*gain p c Γ a b/jump p c ω b := by
    rw [mul_div_assoc]
    apply le_trans _ (mul_le_mul hf.1 hg.2.2 (by positivity) (by linarith only [hf.1]))
    exact le_of_eq (by ring)
  refine ⟨τ,ht.route,ht.endpoint,?_⟩
  rw [ht.first,ht.second]
  refine ⟨h₂,loss_fixed e h hd hr ha,?_⟩
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul,abs_of_pos ((by positivity : 0 < Real.exp ((b-a)*(-3))/(5*K)).trans_le h₂),
    abs_of_pos (by linarith only [hf.1] : 0 < F (coeff p c 1) a ω)]
  have hh : |shift p c Γ a b| ≤ 800/ω := e.estimates.2.2
  have h₃ := hb.entrance (e.thin a (left_mem_Icc.mpr e.span.le))
  have hx : F (coeff p c 1) a ω ≤ 2 := by
    apply hf.2.trans
    rw [div_le_iff₀ (add_pos one_pos (mp a))]
    linarith only [hu,mp a]
  unfold allowance
  linarith only [h₃,mul_le_mul h.bend ((loss e h ha).trans (sub_le_self _ hp.le))
    ((by positivity : 0 < Real.exp ((b-a)*(-3))/(5*K)).le.trans h₂) h₁.le,
    mul_le_mul hx hh (abs_nonneg _) (by norm_num),h₁,show 0 < 800/ω by positivity]

end DH5.Line.Outward
end
