module

public import Solution.SaddleFlux

/-! ### Pointwise estimates for the corrected logarithmic derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def A (K : ℝ) := 1+4*width K
def P (K : ℝ) := 4*A K^3*K
def Q (K : ℝ) := 4*K^2*(1+K)^2
def bendRate (s : Data) (z j : ℝ → ℝ) (t : ℝ) :=
  (s.B*v s z t-w s z t*d s z t)*j t/(v s z t)^2

namespace Window
variable {s : Data} {z j m : ℝ → ℝ} {x y r K t : ℝ} (e : Window s z x y r K)
include e

theorem Ap : 0 < A K := by have := e.Kpos; unfold A width; positivity

theorem numerator {E : ℝ} (he : 0 < E) (hd : 1/E ≤ d s z r) (ht : t ∈ Icc x y) :
    s.B*v s z t-w s z t*d s z t ≤ A K*v s z t-1/(2*E) := by
  have hv : 0 < v s z t := e.speed _ ht
  have hp := e.Kpos
  have hw : 0 < width K := by unfold width; positivity
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (e.div_close ht)).1
    (le_trans (by norm_num) (e.vert _ ht).1 : 0 ≤ w s z t)
  have h₂ := mul_le_mul (e.vert _ ht).1 hd (by positivity)
    (le_trans (by norm_num) (e.vert _ ht).1)
  have h₃ := mul_le_mul_of_nonneg_right (e.vert _ ht).2 (mul_pos hw hv).le
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp e.coef).2 hv.le
  rw [show 1/(2*E) = 1/2*(1/E) by ring]
  unfold A
  linarith only [h₁,h₂,h₃,h₄]

variable (h : Jet s z x y j m)
include h

theorem upper_rate {E : ℝ} (he : 0 < E) (hd : 1/E ≤ d s z r) (hj : 1 ≤ j y)
    (ht : t ∈ Icc x y) : bendRate s z j t ≤ P K*E^2*j y := by
  have hv : 0 < v s z t := e.speed _ ht
  have h₁ := e.numerator he hd ht
  have h₂ := h.pos _ ht
  have h₃ := e.Ap
  have hp := e.Kpos
  have hy := zero_lt_one.trans_le hj
  rw [bendRate]
  rcases le_total (A K*v s z t) (1/(2*E)) with ht'|ht'
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (h₁.trans (sub_nonpos.mpr ht')) h₂.le) (sq_nonneg _)).trans (by unfold P; positivity)
  have h₄ := (div_le_iff₀ (by positivity : (0:ℝ)<2*E)).mp ht'
  have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₄ 2
  rw [div_le_iff₀ (pow_pos hv _),P]
  linarith only [mul_le_mul_of_nonneg_right
    (h₁.trans (sub_le_self _ (show (0:ℝ) ≤ 1/(2*E) by positivity))) h₂.le,
    mul_le_mul_of_nonneg_left (e.flux_bound h hj ht) h₃.le,
    mul_le_mul_of_nonneg_right h₅ (mul_pos h₃ (mul_pos hp hy)).le]

theorem inner_rate {E : ℝ} (he : 0 < E) (hd : 1/E ≤ d s z r)
    (hs : 4*A K*(1+K)*v s z r*E ≤ 1)
    (ht : t ∈ Icc r y) (hu : t ≤ r+v s z r) :
    bendRate s z j t ≤ -(j y/(Q K*E*v s z r^2)) := by
  have ht' : t ∈ Icc x y := ⟨e.center.1.trans ht.1,ht.2⟩
  have hv : 0 < v s z t := e.speed _ ht'
  have hm : 0 < v s z r := e.speed _ e.center
  have ha := e.Ap
  have hk := e.Kpos
  have hn := e.numerator he hd ht'
  have hi : v s z t ≤ (1+K)*v s z r := by
    linarith only [(abs_le.mp (e.lip e.center.1 ht.1 ht.2)).2,
      mul_le_mul_of_nonneg_right hu hk.le]
  have hh : A K*v s z t ≤ 1/(4*E) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs,mul_le_mul_of_nonneg_left hi (mul_pos ha he).le]
  have hw : s.B*v s z t-w s z t*d s z t ≤ -(1/(4*E)) := by
    rw [show 1/(2*E) = 2*(1/(4*E)) by ring] at hn
    linarith only [hn,hh]
  unfold bendRate Q
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (h.pos _ ht').le) (sq_nonneg _))
  have hy := h.pos _ (right_mem_Icc.mpr e.span.le)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hi 2) hy.le,
    mul_le_mul_of_nonneg_right (e.exit_bound h ht) (sq_nonneg ((1+K)*v s z r))]

end Window

end DH5.Line.Core
end
