module

public import Solution.LowerSecant

/-! ### Comparison of the logarithms of the two regular derivative factors with the secants -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Infinity

theorem log_amp {f g : ℝ → ℝ} {x y K : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ t ∈ uIcc x y, |f t-g t| ≤ K) :
    |Real.log (Scalar.amplitude f x y / Scalar.amplitude g x y)| ≤ K*|y-x| := by
  unfold Scalar.amplitude
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact Scalar.short_integral hb

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} {x : ℝ}
    (h : Exact p c C u z m)
include h

theorem error_jet {v : ℝ → ℝ} (g : Graph p v) (hx : |x| ≤ 64)
    (ho : |offset p c v x| ≤ J p c * delta p c C u) :
    |stiff p c v x-Fu p x (v x)| ≤
      ((2*|G p x|+2*|Q p c x|)*2*delta p c C u)/|den p x (v x)|^2 := by
  have hw := h.joins.outlet.field.eps
  have hh : |m₁ p x| ≤ 2 := by
    unfold m₁
    have hh := mul_le_mul hw hx (abs_nonneg _) (by norm_num)
    linarith only [abs_sub 1 (p.ε^2*x),show |(1:ℝ)|=1 from abs_one,
      show |p.ε^2*x| ≤ 1/4096*64 by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]; exact hh]
  have hm : |M p x| ≤ 2 := by
    rw [abs_of_pos (M_pos p _),M]
    have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hv
    linarith only [mul_le_mul hw hv (sq_nonneg x) (by norm_num)]
  have h₁ : |m₁ p x*G p x+M p x*Q p c x| ≤ 2*|G p x|+2*|Q p c x| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    gcongr
  rw [stiff,variation h.root (g.ne x),h.zero,mul_zero,add_zero,abs_div,abs_pow,abs_mul,mul_assoc _ 2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul h₁ (ho.trans (mul_le_mul_of_nonneg_right h.ref.j_range.2 h.delta_pos.le))
    (abs_nonneg _) (by positivity)

theorem distortion_right :
    |Real.log (kR p c C u/fR p C u)| ≤ 2000000000*(a C u)^2*delta p c C u := by
  have ht := h.ref.ha
  have hp := h.delta_pos
  have hi : -64 ≤ α u := by linarith only [h.ref.range.1]
  apply le_trans (log_amp (stiffness (graph_U h.joins.orbit) c)
    (graph_U h.joins.orbit).cont_Fu (K := 20000000*(a C u)^2*delta p c C u) ?_)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith only [mul_le_mul_of_nonneg_left h.ref.range.2
      (mul_nonneg (sq_nonneg (a C u)) hp.le),mul_nonneg (sq_nonneg (a C u)) hp.le]
  intro x hx
  rw [uIcc_of_ge hi] at hx
  have hs := h.ref.span hx
  apply (h.error_jet (graph_U h.joins.orbit) hs
    ((abs_of_pos (above h.root h.joins.orbit x)).le.trans (h.right_offset hx))).trans
  rw [abs_of_pos (den_U h.joins.orbit _),div_le_iff₀ (pow_pos (den_U h.joins.orbit _) _)]
  obtain ⟨h₀,h₁⟩ := polynomial (p := p) h.ref.abs_c hs
  have hk : 2*|G p x|+2*|Q p c x| ≤ 610000*(a C u)^4 := by linarith only [h₀,h₁,h.ref.size]
  have hh := pow_le_pow_left₀ (by positivity) (h.ref.den_lb hx) 2
  linarith only [mul_le_mul_of_nonneg_right hk hp.le,mul_le_mul_of_nonneg_left hh
    (mul_nonneg (sq_nonneg (a C u)) hp.le),mul_nonneg (pow_nonneg ht.le 4) hp.le]

theorem distortion_left :
    |Real.log (fL p C u/kL p c C u)| ≤ 2000000000*u.w^4/u.s^2*delta p c C u := by
  have ht := h.joins.outlet.s_pos
  have hw := h.joins.outlet.pos
  have hp := h.delta_pos
  have hi : u.s ≤ 64 := h.joins.outlet.upper.trans (by norm_num)
  apply le_trans (log_amp (graph_left h.joins.orbit).cont_Fu
    (stiffness (graph_left h.joins.orbit) c)
    (K := 30000000*u.w^4/u.s^2*delta p c C u) ?_)
  · have hs : |64-u.s| ≤ 64 := abs_le.mpr ⟨by linarith only [hi],by linarith only [ht]⟩
    field_simp
    linarith only [hs]
  intro x hx
  rw [uIcc_of_le hi] at hx
  rw [abs_sub_comm]
  have hb := ht.trans_le hx.1
  have hs : |x| ≤ 64 := (abs_of_pos hb).le.trans hx.2
  apply (h.error_jet (graph_left h.joins.orbit) hs (h.left_offset hx)).trans
  have hd := h.joins.outlet.width_lb hx
  have hh := (show 0 < u.w*x^2/2 by positivity).trans_le hd
  rw [div_le_iff₀ (pow_pos hh _)]
  obtain ⟨h₀,h₁⟩ := h.left_poly hx
  have hk : 2*|G p x|+2*|Q p c x| ≤ 3300000*u.w^6*x^2 := by
    linarith only [h₀,h₁,mul_nonneg (pow_nonneg hw.le 6) (sq_nonneg x)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 2)) hp.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity))
  field_simp
  linarith only [pow_le_pow_left₀ ht.le hx.1 2,sq_nonneg x]

end Exact

end DH5.Guide
end
