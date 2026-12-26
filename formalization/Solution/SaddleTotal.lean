module

public import Solution.SaddleBend

/-! ### Accumulation of the negative curvature across the narrow interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core.Window

variable {s : Data} {z j m : ℝ → ℝ} {x y r K t : ℝ} (e : Window s z x y r K)
include e
variable (h : Jet s z x y j m)
include h

theorem total {E : ℝ} (he : 0 < E) (hd : 1/E ≤ d s z r) (hj : 1 ≤ j y)
    (hs : 4*A K*(1+K)*v s z r*E ≤ 1) (hu : r+v s z r ≤ y) :
    m y/j y ≤ 2*K+(y-x)*P K*E^2-1/(Q K*E*v s z r) := by
  let T := bendTerm s z j m
  let b := r+v s z r
  have hv : 0 < v s z r := e.speed _ e.center
  have hr : r ≤ b := le_add_of_nonneg_right hv.le
  have hk := e.Kpos
  have hp : 0 < Q K := by unfold Q; positivity
  have hp' : 0 < P K := by have := e.Ap; unfold P; positivity
  have hy := zero_lt_one.trans_le hj
  have h₁ (a a' : ℝ) (ha : x ≤ a) (haa : a ≤ a') (ha' : a' ≤ y) :
      T a'-T a ≤ (a'-a)*(P K*E^2*j y) :=
    upper haa fun t ht =>
      have ht' : t ∈ Icc x y := ⟨ha.trans ht.1,ht.2.trans ha'⟩
      ⟨_,h.bend_d ht',e.upper_rate h he hd hj ht'⟩
  have h₂ : T b-T r ≤ (b-r)*(-(j y/(Q K*E*v s z r^2))) :=
    upper hr fun t ht => ⟨_,h.bend_d ⟨e.center.1.trans ht.1,ht.2.trans hu⟩,
      e.inner_rate h he hd hs ⟨ht.1,ht.2.trans hu⟩ ht.2⟩
  rw [show (b-r)*(-(j y/(Q K*E*v s z r^2))) = -(1/(Q K*E*v s z r))*j y by
    unfold b; field_simp; ring] at h₂
  have h₃ : T x ≤ 2*K*j y := by
    have hx := left_mem_Icc.mpr e.span.le
    have hz : 0 < v s z x := e.speed _ hx
    rw [show T x = m x+w s z x*j x/v s z x from rfl,h.init,h.start,mul_one,zero_add]
    apply le_trans _ (le_mul_of_one_le_right (mul_pos (by norm_num) hk).le hj)
    rw [div_le_iff₀ hz]
    linarith only [(e.vert _ hx).2,(div_le_iff₀ hk).mp e.left]
  have h₄ : m y ≤ T y := by
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (e.vert _ (right_mem_Icc.mpr e.span.le)).1)
      hy.le) (e.speed _ (right_mem_Icc.mpr e.span.le)).le)
  rw [div_le_iff₀ hy]
  have h₅ := mul_le_mul_of_nonneg_right hr (mul_pos (mul_pos hp' (pow_pos he 2)) hy).le
  linarith only [h₁ x r le_rfl e.center.1 e.center.2,h₁ b y (e.center.1.trans hr) hu le_rfl,
    h₂,h₃,h₄,h₅]

theorem negative (he : 1 ≤ depth s z r)
    (hg : cost x y K+factor K < Real.log (j y)) (hj : 1 ≤ j y)
    (hu : r+v s z r ≤ y)
    (hs : 4*A K*(1+K)*depth s z r ≤ Real.exp (depth s z r))
    (ha : (2*K+(y-x)*P K)*(depth s z r)^2 ≤ Real.exp (depth s z r/2))
    (hb : 2*Q K*depth s z r ≤ Real.exp (depth s z r/2)) :
    m y/j y ≤ -Real.exp (depth s z r/2) := by
  let E := depth s z r
  have hp : 0 < E := zero_lt_one.trans_le he
  have ht : Real.exp E = (v s z r)⁻¹ := by
    rw [show E = -Real.log (v s z r) from rfl,Real.exp_neg,Real.exp_log (e.speed _ e.center)]
  have hv : 0 < v s z r := e.speed _ e.center
  have hk := e.Kpos
  have hh : 4*A K*(1+K)*v s z r*E ≤ 1 := by
    rw [show depth s z r = E from rfl,ht,← one_div,le_div_iff₀ hv] at hs
    linarith only [hs]
  apply (e.total h hp (e.gain h he hg).1.le hj hh hu).trans
  have hq : 0 < Q K := by unfold Q; positivity
  have hm : 2*Real.exp (E/2) ≤ 1/(Q K*E*v s z r) := by
    rw [le_div_iff₀ (by positivity)]
    have hl := mul_le_mul_of_nonneg_right hb (Real.exp_pos (E/2)).le
    change 2*Q K*E*_ ≤ Real.exp (E/2)*_ at hl
    rw [← Real.exp_add,add_halves,ht,← one_div,le_div_iff₀ hv] at hl
    linarith only [hl]
  have hd : 1 ≤ E^2 := one_le_pow₀ he
  change (2*K+(y-x)*P K)*E^2 ≤ Real.exp (E/2) at ha
  change _ ≤ -Real.exp (E/2)
  linarith only [hm,ha,mul_le_mul_of_nonneg_left hd hk.le]

end DH5.Line.Core.Window
end
