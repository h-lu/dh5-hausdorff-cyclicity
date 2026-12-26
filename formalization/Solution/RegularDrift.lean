module

public import Solution.RegularAlgebra

/-! ### Comparison of the two projected endpoint drifts -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p D E L R δ ω : ℝ}

theorem ratio_drift (hl : 0 < L) (hr : 0 < R)
    (hw : ω ≤ cap) (hc : D ≤ 3*E)
    (h₁ : |D-L| ≤ 200000*ω*L) (h₂ : |E-R| ≤ 200000*ω*R) :
    L ≤ 5*R ∧ E*L ≤ 2*R*D := by
  have hg : 200000*ω ≤ 1/10 := by unfold cap at hw; linarith only [hw]
  have h₃ : 0.9*L ≤ D := by
    linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right hg hl.le]
  have h₄ : E ≤ 1.1*R := by
    linarith only [(abs_le.mp h₂).2,mul_le_mul_of_nonneg_right hg hr.le]
  constructor
  · linarith only [hc,h₃,h₄,hr]
  linarith only [mul_le_mul_of_nonneg_right h₃ hr.le,mul_le_mul_of_nonneg_right h₄ hl.le,
    mul_pos hl hr]

theorem strict_drift (he : 0 < E) (hl : 0 < L) (hr : 0 < R)
    (hw : 1000000000000*ω ≤ δ) (hp : 0 < ω)
    (hc : D ≤ (1-δ/2)*E)
    (h₁ : |D-L| ≤ 200000*ω*L) (h₂ : |E-R| ≤ 200000*ω*R) (hs : ω ≤ cap) :
    L ≤ R := by
  have h : D ≤ 3*E := by
    linarith only [hc,he,mul_le_mul_of_nonneg_right hw he.le,mul_pos hp he]
  have h₃ := (ratio_drift hl hr hs h h₁ h₂).1
  have h₄ : R/2 ≤ E := by
    have hh : 200000*ω ≤ 1/2 := by unfold cap at hs; linarith only [hs]
    linarith only [(abs_le.mp h₂).1,mul_le_mul_of_nonneg_right hh hr.le]
  linarith only [hc,(abs_le.mp h₁).1,(abs_le.mp h₂).2,
    mul_le_mul_of_nonneg_left h₃ hp.le,mul_le_mul_of_nonneg_left h₄ hp.le,mul_pos hp hr,
    mul_le_mul_of_nonneg_right hw he.le]

theorem large_drift {x y v w r s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hω : ω ≤ cap) (hxy : 100000000*y ≤ x) (hx : 0 ≤ x)
    (hl : |D-(p-r+s)| ≤ 1000000*(y*|p|+ω*(|r|+s)))
    (hr : E-(p+v+w) ≤ -0.25*x*|p|+1000000*ω*(|v|+w))
    (hc : D-E ≤ 0.01*x*|p|+0.01*(|v|+w))
    (h : v ≤ 0 → r ≤ 0) :
    -(1.05*w) ≤ v := by
  by_cases hv : 0 ≤ v
  · linarith only [hv,hw]
  have hv' := le_of_not_ge hv
  have hu := h hv'
  have h₁ := (abs_le.mp hl).1
  rw [abs_of_nonpos hu] at h₁
  rw [abs_of_nonpos hv'] at hr hc
  have hd : 1000000*ω ≤ 0.001 := by unfold cap at hω; linarith only [hω]
  linarith only [hw,h₁,hr,hc,mul_le_mul_of_nonneg_right hxy (abs_nonneg p),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ -r+s by linarith only [hu,hs]),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ -v+w by linarith only [hv',hw]),
    mul_nonneg hx (abs_nonneg p),hu,hs]

theorem shifted_drift {x y v w : ℝ} (hw : 0 ≤ w) (hv : -(1.05*(w*Lane.v x^2)) ≤ v*Lane.v x)
    (hh : |y-x| ≤ 1/10) : -(1.2*(w*Lane.v y^2)) ≤ v*Lane.v y := by
  have h₀ : Lane.v y ≥ 0.9*Lane.v x := by
    rw [show Lane.v y = Lane.v x*Real.exp (x-y) by
      rw [Lane.v,Lane.v,← Real.exp_add,show -x+(x-y) = -y by ring],mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp hh).2,Real.add_one_le_exp (x-y)] : 0.9 ≤ Real.exp (x-y)) (vp x).le
  have h₁ : -(1.05*(w*Lane.v x)) ≤ v := by
    apply le_of_mul_le_mul_right _ (vp x)
    linarith only [hv]
  linarith only [mul_le_mul_of_nonneg_right h₁ (vp y).le,
    mul_le_mul_of_nonneg_left h₀ (mul_nonneg hw (vp y).le),mul_nonneg hw (sq_nonneg (Lane.v y))]

end DH5.Line.Regular
end
