module

public import Solution.TimeScale

/-! ### Time bounds when the quadratic drift dominates the rescaled constant -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Times

variable {p a b r s T U C : ℝ} {x y : ℝ → ℝ}
variable {m : ℝ}

theorem barrier (hb : 0 < b) (hp : 0 < p) (hm : 0 < m) (he : b = p*m^2)
    (ha : -p*m/2 ≤ a) {z : ℝ} (hz : 0 < z) :
    p*m ≤ drive p a b z ∧ p*(z-m/2) ≤ drive p a b z := by
  unfold drive
  have h : 2*p*m ≤ p*z+b/z := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hz,he]
    linarith only [mul_nonneg hp.le (sq_nonneg (m-z))]
  constructor <;> linarith only [ha,h,mul_pos hp hm,div_pos hb hz]

theorem right_fast (h : Clock p a b 1 s U y) (hp : 0 < p) (hm : 0 < m)
    (hs : s ≤ m) (hu : m ≤ 1) (he : b = p*m^2) (ha : -p*m/2 ≤ a) :
    p*U ≤ 1+Real.log 2-Real.log m := by
  obtain ⟨t,ht,ht'⟩ := h.at_value (show m ∈ Icc s 1 from ⟨hs,hu⟩)
  have hb : 0 < b := he.symm ▸ mul_pos hp (pow_pos hm _)
  have h₁ := Core.upper_exp (u := fun r => y r-m/2) (K := -p) ht.1 (by
    intro r hr
    have hi : r ∈ Icc 0 U := ⟨hr.1,hr.2.trans ht.2⟩
    refine ⟨_,(h.ode _ hi).sub_const _,?_⟩
    rw [neg_mul]; exact neg_le_neg (barrier hb hp hm he ha (h.pos r hi)).2)
  have h₂ := Core.upper (f := y) (K := -(p*m)) ht.2 (by
    intro r hr
    have hi : r ∈ Icc 0 U := ⟨ht.1.trans hr.1,hr.2⟩
    exact ⟨_,h.ode _ hi,neg_le_neg (barrier hb hp hm he ha (h.pos r hi)).1⟩)
  rw [ht',h.start,sub_zero] at h₁
  rw [ht'] at h₂
  have h₃ : m/2 ≤ Real.exp (t* -p) := by
    linarith only [h₁,mul_pos hm (Real.exp_pos (t* -p))]
  have h₄ := Real.log_le_log (half_pos hm) h₃
  rw [Real.log_div hm.ne' (by norm_num),Real.log_exp] at h₄
  have h₅ : p*(U-t) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [h₂,h.pos U (right_mem_Icc.mpr h.duration.le)]
  linarith only [h₄,h₅]

theorem left_fast (h : Clock p (-a) b r s T x) (hp : 0 < p) (hm : 0 < m)
    (hs : s ≤ m) (hu : m ≤ r) (he : b = p*m^2) (ha : -p*m/2 ≤ a) :
    Real.log r - Real.log 4 - Real.log m ≤ p*T := by
  obtain ⟨t,ht,ht'⟩ := h.at_value (show m ∈ Icc s r from ⟨hs,hu⟩)
  have h₁ := Core.lower_exp (u := fun z => x z+3*m) (K := -p) ht.1 (by
    intro z hz
    have hi : z ∈ Icc 0 T := ⟨hz.1,hz.2.trans ht.2⟩
    have hx := h.pos z hi
    have h₀ : m ≤ x z := ht'.symm.le.trans (h.monotone hz.1 ht.2 hz.2)
    have hh : b/x z ≤ p*m := by
      rw [div_le_iff₀ hx,he]; linarith only [mul_le_mul_of_nonneg_left h₀ (mul_pos hp hm).le]
    refine ⟨_,(h.ode _ hi).add_const _,?_⟩
    unfold drive; linarith only [hh,ha,mul_pos hp hm])
  rw [ht',h.start,sub_zero] at h₁
  have hr := hm.trans_le hu
  have h₂ : r*Real.exp (t* -p) ≤ 4*m := by
    linarith only [h₁,mul_pos hm (Real.exp_pos (t* -p))]
  have h₃ := Real.log_le_log (mul_pos hr (Real.exp_pos _)) h₂
  rw [Real.log_mul hr.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul (by norm_num) hm.ne'] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left ht.2 hp.le]

namespace Comparison
variable (e : Comparison p a b r s T U C x y)
include e

theorem root (h : 100*b ≤ p) :
    ∃ m, 0 < m ∧ m ≤ 1/10 ∧ s ≤ m ∧ b = p*m^2 ∧ -p*m/2 ≤ a ∧ a ≤ 2*p*m := by
  have hp : 0 < p := by linarith only [h,e.bpos]
  let m := Real.sqrt (b/p)
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos e.bpos hp)
  have he : b = p*m^2 := by rw [show m^2 = _ from Real.sq_sqrt (div_pos e.bpos hp).le,
    mul_div_cancel₀ _ hp.ne']
  have hs : s ≤ m := by
    apply le_of_sq_le_sq _ hm.le
    apply le_of_mul_le_mul_left _ hp
    rw [← he]; exact e.short.le
  have hu : m ≤ 1/10 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_left _ hp
    rw [← he]; linarith only [h]
  obtain ⟨t,ht,ht'⟩ := e.left.at_value (show m ∈ Icc s r from
    ⟨hs,by linarith only [hu,e.large]⟩)
  have hh := e.left.adv _ ht
  rw [ht',speed,he,mul_div_cancel_right₀ _ (pow_pos hm 2).ne'] at hh
  refine ⟨m,hm,hu,hs,he,?_,?_⟩
  · linarith only [e.low,he,mul_le_mul_of_nonneg_left hu (mul_pos hp hm).le,mul_pos hp hm]
  field_simp at hh
  linarith only [hh]

end Comparison

end DH5.Line.Times
end
