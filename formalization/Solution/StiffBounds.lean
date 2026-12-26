module

public import Solution.QuadraticTest

/-! ### Bounds for the coefficients of the distance equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide.Exact

open Chart Infinity

variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} {x : ℝ}
  (h : Exact p c C u z m)
include h

theorem small_size : Bottom.size p ≤ 20*u.w^6 := by
  have hx := h.joins.outlet
  have ht := hx.scale
  rw [div_le_iff₀ hx.t_pos] at ht
  have hm := ht.trans (mul_le_mul_of_nonneg_left (hx.lt.le.trans hx.upper) (by positivity))
  have h₀ := (a₀ p).trans (sq_le hx.field.scale.le (hx.field.tiny.trans (by norm_num)))
  unfold Bottom.size
  rw [abs_of_pos hx.field.delta]
  linarith only [a₁ p,h₀,hm,hx.tail,hx.field.delta,pow_nonneg hx.pos.le 6]

theorem left_poly (hx : x ∈ Icc u.s 64) :
    |G p x| ≤ 3*u.w^6*x^2 ∧ |Q p c x| ≤ 1600000*u.w^6*x^2 := by
  have hh := h.joins.outlet
  have hg := hh.G_bound (hh.outer hx)
  refine ⟨hg,?_⟩
  have hp := hh.pos
  rcases le_total x (1/4) with hl|hl
  · rw [factor p c x,h.zero,zero_add,abs_mul] at hg
    have ht : 1/4 ≤ |x-c| := le_trans (by linarith only [h.ref.c_range.1,hl]) (neg_le_abs _)
    linarith only [hg,mul_le_mul_of_nonneg_right ht (abs_nonneg (Q p c x)),mul_nonneg (pow_nonneg hp.le 6)
      (sq_nonneg x)]
  have he : |x| ≤ 64 := abs_le.mpr ⟨by linarith only [hl],hx.2⟩
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hl 2
  linarith only [(polynomial (p := p) h.ref.abs_c he).1,h.small_size,
    mul_le_mul_of_nonneg_left hv (pow_nonneg hp.le 6)]

theorem left_stiff (hx : x ∈ Icc u.s 64) :
    stiff p c (left C) x ≤ 0 ∧
    |stiff p c (left C) x + 1| ≤ 5000000*u.w^5 + 10000*p.ε^2 := by
  have hs := h.joins.outlet.s_pos.trans_le hx.1
  have hv := pos_V h.joins.orbit.2 x
  have hw := h.joins.outlet.pos
  obtain ⟨hg,hq⟩ := h.left_poly hx
  have hd := den_V h.joins.orbit x
  have he : 1600000*u.w^6 ≤ u.w/2 := by
    linarith only [hw,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hw.le h.joins.outlet.small 5) hw.le]
  have hm : 1/2 ≤ m₁ p x := by
    unfold m₁
    linarith only [h.joins.outlet.field.eps,mul_le_mul_of_nonneg_left hx.2 (sq_nonneg p.ε)]
  have hk : 0 ≤ -m₁ p x * left C x+Q p c x := by
    unfold left
    linarith only [mul_le_mul_of_nonneg_right hm hv.le,h.joins.outlet.after hx,
      mul_le_mul_of_nonneg_right he (sq_nonneg x),(neg_le_abs _).trans hq]
  refine ⟨div_nonpos_of_nonneg_of_nonpos hk hd.le,?_⟩
  have hh := h.joins.outlet.width_lb hx
  have hn : V C x ≤ 2*|den p x (left C x)| := by
    rw [abs_of_neg (show den p x (left C x) < 0 from hd),den,left]
    linarith only [le_mul_of_one_le_left hv.le (M_ge p x),h.joins.outlet.after hx,
      (le_abs_self _).trans hg,mul_le_mul_of_nonneg_right he (sq_nonneg x),sq_nonneg x,
      mul_nonneg (pow_nonneg hw.le 6) (sq_nonneg x)]
  have hc : |M p x-m₁ p x| ≤ 5000*p.ε^2 := by
    rw [M,m₁,abs_le]
    have hu := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg p.ε)
    have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hx.2 2) (sq_nonneg p.ε)
    constructor <;> linarith only [hu,hy,mul_nonneg (sq_nonneg p.ε) (sq_nonneg x),
      mul_nonneg (sq_nonneg p.ε) hs.le,sq_nonneg p.ε]
  have hd' : den p x (left C x) ≠ 0 := hd.ne
  rw [stiff,K,div_add_one hd',abs_div,div_le_iff₀ (abs_pos.mpr hd'),
    show -m₁ p x*left C x+Q p c x+den p x (left C x) =
      (M p x-m₁ p x)*left C x+(Q p c x+G p x) by unfold den; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_right (abs_add_le _ _) _).trans
  rw [abs_mul,show |left C x| = V C x by rw [left,abs_neg,abs_of_pos hv]]
  linarith only [hg,hq,mul_le_mul_of_nonneg_left hh (pow_nonneg hw.le 5),
    mul_le_mul hc hn hv.le (by positivity),mul_nonneg (pow_nonneg hw.le 6) (sq_nonneg x)]

end DH5.Guide.Exact
end
