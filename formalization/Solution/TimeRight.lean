module

public import Solution.TimeLeft

/-! ### Cost of the right flight in the slowly drifting regime -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Times

variable {p a b r s T U C : ℝ} {x y : ℝ → ℝ}

theorem tangent {z : ℝ} (hz : 0 < z) (hb : 0 < b) : b*(2-z) ≤ b/z := by
  rw [le_div_iff₀ hz]
  linarith only [mul_nonneg hb.le (sq_nonneg (z-1))]

theorem right_slow (h : Clock p a b 1 s U y) (hh : p ≤ 0.5*b) (hb : 0 < b)
    (hs : 0 < s) : 0.5*b*U ≤ Real.log (1+b/speed p a b 1) := by
  let D := speed p a b 1
  have hp : 0 < D := h.top
  let g := fun t => D+0.5*b*(1-y t)
  have hg (t : ℝ) (ht : t ∈ Icc 0 U) : 0 < g t :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg (by positivity) (sub_nonneg.mpr (h.high _ ht)))
  have hc := Core.climb (f := fun t => Real.log (g t)) (K := 0.5*b) h.duration.le (by
    intro t ht
    have h₀ := h.pos t ht
    have h₁ := h.high t ht
    have he : g t ≤ drive p a b (y t) := by
      simp only [g,D,speed,one_pow,div_one,drive]
      linarith only [tangent h₀ hb,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h₁)]
    refine ⟨_,((((h.ode t ht).const_sub 1).const_mul (0.5*b)).const_add D).log (hg _ ht).ne',?_⟩
    rw [neg_neg,le_div_iff₀ (hg _ ht)]
    exact mul_le_mul_of_nonneg_left he (by positivity))
  have h₀ : g 0 = D := by simp [g,h.start]
  rw [h₀,sub_zero,← Real.log_div (hg _ (right_mem_Icc.mpr h.duration.le)).ne' hp.ne',
    mul_comm] at hc
  apply hc.trans
  apply Real.log_le_log (div_pos (hg _ (right_mem_Icc.mpr h.duration.le)) hp)
  change g U/D ≤ 1+b/D
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  unfold g
  rw [h.finish]
  linarith only [hb,mul_pos hb hs]

theorem right_medium (h : Clock p a b 1 s U y) (hh : 0.5*b ≤ p) (hb : 0 < b)
    (ha : -1.2*b ≤ a) (hs : 0 < s) : 0.25*b*U ≤ 1 := by
  have he := Core.upper (f := y) (K := -(0.25*b)) h.duration.le (by
    intro t ht
    have h₀ := h.pos t ht
    have h₁ := h.high t ht
    refine ⟨_,h.ode t ht,?_⟩
    unfold drive
    linarith only [tangent h₀ hb,ha,hb,mul_le_mul_of_nonneg_left h₁ hb.le,
      mul_le_mul_of_nonneg_right hh h₀.le])
  rw [h.start,h.finish] at he
  linarith only [he,hs]

namespace Comparison
variable (e : Comparison p a b r s T U C x y)
include e

theorem right_cost (h : p ≤ 100*b) : b*U ≤ 5000+0.01*b*T := by
  have hs := e.stall h
  have hw : 0 ≤ b*T := mul_nonneg e.bpos.le e.left.duration.le
  rcases le_total p (0.5*b) with hh|hh
  · have hl := e.left.top
    have hr := e.right.top
    have hb : 1+b/speed p a b 1 ≤ 5*(1+b/speed p (-a) b r) := by
      have he : b/speed p a b 1 ≤ 5*b/speed p (-a) b r := by
        rw [div_le_div_iff₀ hr hl]
        linarith only [mul_le_mul_of_nonneg_left e.ratio e.bpos.le]
      rw [mul_div_assoc] at he
      linarith only [he]
    have hg := e.bpos
    have h₁ := Real.log_le_log (by positivity : 0 < 1+b/speed p a b 1) hb
    rw [Real.log_mul (by norm_num) (by positivity)] at h₁
    linarith only [right_slow e.right hh hg e.S,h₁,Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<5),hs,hw]
  linarith only [right_medium e.right hh e.bpos e.low e.S,hw]

theorem log_cost (h : p ≤ 100*b) :
    Real.log (2*speed p a b 1/speed p (-a) b r) ≤ 3000+0.001*b*T := by
  have hp := e.left.top
  have hh : 2*speed p a b 1/speed p (-a) b r ≤ 404*(1+b/speed p (-a) b r) := by
    rw [div_le_iff₀ hp]
    rw [mul_assoc (404:ℝ),add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [(e.bounded h).2,hp]
  have he := Real.log_le_log (div_pos (mul_pos (by norm_num) e.right.top) hp) hh
  rw [Real.log_mul (by norm_num) (by have := e.bpos; positivity)] at he
  linarith only [he,e.stall h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<404)]

theorem impossible : False := by
  rcases le_total (100*b) p with h|h
  · exact e.fast h
  have h₁ : T-U ≤ C+2*Real.log r+(3000+0.001*b*T) := by
    linarith only [e.time,e.log_cost h]
  have h₂ := mul_le_mul_of_nonneg_left h₁ e.bpos.le
  have h₃ : 0 ≤ C+2*Real.log r+(3000+0.001*b*T) := by
    linarith only [e.far',e.cost,mul_pos e.bpos e.left.duration]
  linarith only [h₂,mul_le_mul_of_nonneg_right e.small_b h₃,e.distance h,e.right_cost h,
    e.far,e.cost]

end Comparison

end DH5.Line.Times
end
