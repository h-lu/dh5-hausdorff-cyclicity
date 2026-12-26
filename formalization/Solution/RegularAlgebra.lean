module

public import Solution.RegularInequality

/-! ### Consequences of the velocity inequality at bounded and escaping launches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p D E L b z ω δ X v w : ℝ}

theorem Need.strict (h : Need p D E L b z) (hd : 0 < D) (he : 0 < E)
    (hp : |p| ≤ 1/10) (hw : z ≤ ω) (hz : 0 ≤ z) (hδ : 1000000000000*ω ≤ δ)
    (hL : 0 ≤ L) (hl : L ≤ 1-δ) (hb : b*D ≤ ω) :
    D ≤ (1-δ/2)*E := by
  by_contra! hh
  have h₀ := mul_le_mul_of_nonneg_right hw he.le
  have h₁ := mul_le_mul_of_nonneg_right hw hd.le
  have h₂ := mul_le_mul_of_nonneg_right hδ he.le
  have h₃ := mul_le_mul_of_nonneg_right hδ hd.le
  have h₄ := mul_le_mul_of_nonneg_right hl he.le
  have h₅ : 0 < D-L*E := by linarith only [hh,h₄,h₂,h₀,mul_nonneg hz he.le]
  have h₆ : 0.9*(D-L*E) ≤ (D-L*E)*(1-p) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hp).2]) h₅.le
  unfold Need at h
  by_cases h₇ : D ≤ 2*E
  · linarith only [h,h₆,h₄,h₂,h₀,mul_le_mul_of_nonneg_right h₇ hz,
      mul_le_mul_of_nonneg_right hb he.le,hh,mul_nonneg hz he.le]
  have h₈ : ω ≤ 1/1000000000000 := by
    linarith only [hL,hl,hδ]
  linarith only [h,h₆,h₄,h₀,h₁,h₂,h₇,mul_le_mul_of_nonneg_right hb he.le,mul_nonneg hz he.le,
    mul_le_mul_of_nonneg_right h₈ hd.le,mul_le_mul_of_nonneg_right h₈ he.le,he]

theorem Need.comparable (h : Need p D E L b z) (hd : 0 < D) (he : 0 < E)
    (hp : |p| ≤ 1/10) (hw : z ≤ cap) (hl : L ≤ 2) (hb : b*D ≤ cap) :
    D ≤ 3*E := by
  by_contra! hh
  have h₁ := mul_le_mul_of_nonneg_right hl he.le
  have h₂ := mul_le_mul_of_nonneg_right hw (add_pos hd he).le
  have h₃ := mul_le_mul_of_nonneg_right hb he.le
  have h₄ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hp)
    (by linarith only [hh,h₁,he] : 0 ≤ D-L*E)
  unfold cap at h₂ h₃
  unfold Need at h
  linarith only [h₁,h₂,h₃,h₄,h,hh,he]

theorem Need.fine (h : Need p D E L b z) (hd : 0 < D) (he : 0 < E)
    (hp : |p| ≤ 1/10) (h₀ : D ≤ 3*E) (h₁ : E ≤ 2*|p|+4*(|v|+w))
    (h₂ : E ≤ cap) (hx : 0 ≤ X) (hu : X ≤ cap) (hw : 0 ≤ w)
    (hn : 0 ≤ z) (hz : z ≤ X*cap+(|v|+w)) (hl : L ≤ 1+0.001*X) (hb : b ≤ X) :
    D-E ≤ 0.01*X*|p|+0.01*(|v|+w) := by
  have hy := add_nonneg (abs_nonneg v) hw
  have h₃ : E*X ≤ 2*X*|p|+4*cap*(|v|+w) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hx,mul_le_mul_of_nonneg_right hu hy]
  have h₄ := mul_le_mul_of_nonneg_left h₂ hy
  have h₅ := mul_le_mul_of_nonneg_left hz (add_pos hd he).le
  have h₆ := mul_le_mul_of_nonneg_right hb (mul_pos hd he).le
  have h₇ := mul_le_mul_of_nonneg_right hl he.le
  have h₈ : X*D*E ≤ 3*cap*(E*X) := by
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [h₀,h₂] : D ≤ 3*cap)
      (mul_nonneg he.le hx)]
  have h₉ : D-E ≤ 0.002*E*X+10000000000*(D+E)*z := by
    by_cases ha : D ≤ L*E
    · have hz' : 0 ≤ (D+E)*z := mul_nonneg (add_pos hd he).le hn
      linarith only [ha,h₇,hz',mul_nonneg he.le hx]
    have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hp)
      (by linarith only [ha] : 0 ≤ D-L*E)
    have hq := mul_nonneg (add_pos hd he).le hn
    unfold Need at h
    unfold cap at h₈
    linarith only [hm,h,h₆,h₇,h₈,hq,mul_nonneg he.le hx]
  have hcap : 0 < cap := by norm_num [cap]
  have h₁₀ : (D+E)*z ≤ 4*(E*X*cap+cap*(|v|+w)) := by
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_right h₀ (add_nonneg (mul_nonneg hx hcap.le) hy)]
  unfold cap at h₁₀ h₃
  exact h₉.trans (by linarith only [h₁₀,h₃,hy,mul_nonneg hx (abs_nonneg p)])

end DH5.Line.Regular
end
