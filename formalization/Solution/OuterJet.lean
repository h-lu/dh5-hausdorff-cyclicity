module

public import Solution.PairApply

/-! ### Weighted estimates for the outgoing variational equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Outlet

open Chart LogSlope

variable {p : Params} {C : Orbit} {t w s x : ℝ} (h : Outlet p C t w s)
include h

theorem outer {x : ℝ} (hx : x ∈ Icc s 64) : x ∈ Icc t 64 := ⟨h.lt.le.trans hx.1,hx.2⟩

theorem width_lb (hx : x ∈ Icc s 64) : w*x^2/2 ≤ |den p x (left C x)| := by
  have hv := h.after hx
  have hm := le_mul_of_one_le_left (pos_V h.orbit.2 x).le (M_ge p x)
  have hw : 3*w^6 ≤ w/2 := by
    have ha := pow_le_pow_left₀ h.pos.le h.small 5
    linarith only [h.pos,mul_le_mul_of_nonneg_left ha h.pos.le]
  have hg := (le_abs_self _).trans ((h.G_bound (h.outer hx)).trans
    (mul_le_mul_of_nonneg_right hw (sq_nonneg x)))
  apply le_trans _ (neg_le_abs _)
  unfold den left
  linarith only [hv,hm,hg]

theorem H_bound (hx : x ∈ Icc s 64) : |H p x| ≤ 3*x := by
  have hp := h.s_pos.trans_le hx.1
  have ht : x ∈ Icc (μ p) 64 := ⟨h.le.trans (h.outer hx).1,hx.2⟩
  obtain ⟨hm,hp',hn,hl,_⟩ := h.field.data ht
  have hv : P p x ≤ x := sub_le_self _ (mul_nonneg h.field.delta.le (sq_nonneg _))
  have hg : |G p x| ≤ x := by
    have hh := mul_le_mul (h.pow.trans h.small) hx.2 hp.le (by norm_num)
    linarith only [h.G_bound (h.outer hx),mul_le_mul_of_nonneg_right hh hp.le,hp]
  rw [abs_of_pos (h.field.positive ht)]
  change M p x*P p x - m₁ p x*G p x ≤ _
  linarith only [mul_le_mul hm hv (by linarith only [hp,hp']) (by norm_num),
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hg) hn.le,mul_le_mul_of_nonneg_right hl hp.le]

theorem product_bound (hx : x ∈ Icc s 64) :
    |G p x| * |H p x| ≤ 9*w^6*x^3 := by
  have hp := h.pos
  refine (mul_le_mul (h.G_bound (h.outer hx)) (h.H_bound hx) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem Fu_bound (hx : x ∈ Icc s 64) :
    |x*(Fu p x (left C x)+1)| ≤ 300000*p.ε^2 + 36*w^4 := by
  have hp := h.s_pos.trans_le hx.1
  have hw := h.pos
  have hm := M_ge p x
  have hm' := M_pos p x
  rw [Fu,sub_add_eq_add_sub,mul_sub]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [show x*(-m₁ p x/M p x + 1) = (x^2+x^3)*p.ε^2/M p x by
      field_simp; unfold M m₁; ring,abs_of_nonneg (by positivity)]
    apply (div_le_self (by positivity) hm).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [pow_le_pow_left₀ hp.le hx.2 2,pow_le_pow_left₀ hp.le hx.2 3]
  rw [← mul_div_assoc,abs_div,abs_mul,abs_of_pos hp,abs_mul,abs_mul,abs_of_pos hm',abs_pow,
    div_le_iff₀ (mul_pos hm' (pow_pos (abs_pos.mpr ((graph_left h.orbit).ne _)) _))]
  refine (mul_le_mul_of_nonneg_left (h.product_bound hx) hp.le).trans ?_
  have hd := le_mul_of_one_le_left (sq_nonneg |den p x (left C x)|) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (h.width_lb hx) 2).trans hd) (by positivity))
  exact le_of_eq (by ring)

theorem Fuu_bound (hx : x ∈ Icc s 64) :
    |x^3*Fuu p x (left C x)| ≤ 144*w^3 := by
  have hp := h.s_pos.trans_le hx.1
  have hw := h.pos
  rw [Fuu,← mul_div_assoc,abs_div,abs_mul,abs_pow,abs_of_pos hp,mul_assoc (2:ℝ),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_pow,
    div_le_iff₀ (pow_pos (abs_pos.mpr ((graph_left h.orbit).ne _)) _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.product_bound hx) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (h.width_lb hx) 3) (by positivity))
  exact le_of_eq (by ring)

end DH5.Infinity.Outlet
end
