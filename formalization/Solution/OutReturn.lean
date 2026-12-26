module

public import Solution.OutEndpoint

/-! ### Derivative and curvature estimates for the right-hand joining map -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane Scalar
variable {p : Params} {c a b ω K : ℝ} {Γ : Orbit}
variable (e : Run p c Γ ω a b) (h : End p c ω b K)
include e h

theorem jump_lb : 1/4 ≤ jump p c ω b := by
  have ht := (e.band _ (left_mem_Icc.mpr e.span.le)).tiny
  unfold Lane.tiny at ht
  apply le_of_mul_le_mul_left _ (mp b)
  linarith only [h.high,ht,ml b]

theorem jump_p : 0 < jump p c ω b := lt_of_lt_of_le (by norm_num) (jump_lb e h)

theorem amp_gain : 0 < gain p c Γ a b/jump p c ω b ∧
    gain p c Γ a b/jump p c ω b ≤ 4 ∧
    Real.exp ((b-a)*(-3))/K ≤ gain p c Γ a b/jump p c ω b := by
  have h₁ := amplitude_pos (first p c Γ) a b
  have h₂ : amplitude (first p c Γ) a b ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mp b)
    rw [mul_one]
    apply e.estimates.2.1.trans
    rw [m,m,← one_div,← one_div]
    exact one_div_le_one_div_of_le (add_pos one_pos (vp _))
      (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg e.span.le)))
  refine ⟨div_pos h₁ (jump_p e h),?_,div_le_div₀ h₁.le e.estimates.1 (jump_p e h) h.bounded⟩
  rw [div_le_iff₀ (jump_p e h),gain]
  linarith only [h₂,jump_lb e h]

theorem loss (ha : graph p c Γ a = ω) :
    F (coeff p c 1) a ω*gain p c Γ a b/jump p c ω b ≤ 1-ω := by
  have hs := e.band _ (left_mem_Icc.mpr e.span.le)
  rw [ha] at hs
  have hp := hs.pos
  have ht := hs.tiny
  unfold Lane.tiny at ht
  have hv : m a ≤ m b := by
    rw [m,m,← one_div,← one_div]
    exact one_div_le_one_div_of_le (add_pos one_pos (vp _))
      (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg e.span.le)))
  have h₀ : m a/(1+m a) ≤ 1/2-10*ω := by
    rw [div_le_iff₀ (add_pos one_pos (mp a))]
    linarith only [h.room,hv,mul_le_mul_of_nonneg_left (ml a) hp.le]
  have h₁ := mul_le_mul_of_nonneg_right (hs.launch rfl).2 (mp a).le
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₁
  have h₂ : F (coeff p c 1) a ω*m a ≤ 1/2-7*ω := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 1+5*ω),sq_nonneg ω,hp]
  rw [div_le_iff₀ (jump_p e h)]
  apply le_of_mul_le_mul_left _ (mp b)
  have hf : 0 < F (coeff p c 1) a ω := by linarith only [(hs.launch rfl).1]
  unfold gain
  linarith only [h₂,mul_le_mul_of_nonneg_left e.estimates.2.1 hf.le,
    mul_le_mul_of_nonneg_left h.high (by linarith only [ht] : 0 ≤ 1-ω),sq_nonneg ω,hp]

def allowance (K ω : ℝ) := 1+800/ω+4*K+(3+20000/ω)+2*(800/ω)

theorem vertical :
    ∃ τ, Route (normalField p) (point p c 1 a) (sloped p c ω) (graph p c Γ a) τ ∧
      τ (graph p c Γ a) = b ∧
      Real.exp ((b-a)*(-3))/K ≤ -deriv τ (graph p c Γ a) ∧
      -deriv τ (graph p c Γ a) ≤ 4 ∧ |bend τ (graph p c Γ a)| ≤ allowance K ω := by
  obtain ⟨τ,ht⟩ := e.vertical (jump_p e h)
  have hg := amp_gain e h
  refine ⟨τ,ht.route,ht.endpoint,?_⟩
  rw [ht.second,ht.first,neg_div,neg_neg]
  refine ⟨hg.2.2,hg.2.1,?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_pos hg.1]
  have hh : |shift p c Γ a b| ≤ 800/ω := e.estimates.2.2
  have hp := (e.band _ (left_mem_Icc.mpr e.span.le)).pos
  unfold allowance
  linarith only [hh,h.large,mul_le_mul h.bend hg.2.1 hg.1.le (zero_le_one.trans h.large),
    show 0 < 800/ω by positivity,show 0 < 20000/ω by positivity]

theorem constant (ha : graph p c Γ a = ω) :
    ∃ τ, Route (normalField p) (base p c ω) (sloped p c ω) a τ ∧ τ a = b ∧
      Real.exp ((b-a)*(-3))/(5*K) ≤ deriv τ a ∧ deriv τ a ≤ 1-ω ∧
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
  refine ⟨h₂,loss e h ha,?_⟩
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
