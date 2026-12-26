module

public import Solution.Projection

/-! ### A lower bound for the projected speed from the distance traversed -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

variable {y w g : ℝ → ℝ} {T : ℝ}

structure Crosses (y w g : ℝ → ℝ) (T : ℝ) : Prop where
  time : 0 < T
  ode : ∀ t ∈ Icc 0 T, HasDerivAt y (w t) t
  speed : ∀ t ∈ Icc 0 T, HasDerivAt w (g t*w t) t
  cont : ContinuousOn g (Icc 0 T)
  bound : ∀ t ∈ Icc 0 T, |g t| ≤ 1/32
  distance : 1/4 ≤ |y T-y 0|

namespace Crosses
variable (h : Crosses y w g T)
include h

theorem middle : ∃ r ∈ Ioo 0 T, w r = (y T-y 0)/T := by
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope y h.time
    (fun t ht => (h.ode t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h.ode t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(h.ode _ (Ioo_subset_Icc_self hr)).deriv,sub_zero] at he
  exact ⟨r,hr,he⟩

theorem oriented (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < w t * (y T-y 0) := by
  obtain ⟨r,hr,he⟩ := h.middle
  obtain ⟨b,_,hb⟩ := growth h.speed h.bound _ _ (Ioo_subset_Icc_self hr) ht h.cont
  have hn := abs_pos.mp (lt_of_lt_of_le (by norm_num) h.distance)
  rw [hb,he,mul_assoc,div_mul_eq_mul_div,← sq]
  exact mul_pos (Real.exp_pos _) (div_pos (sq_pos_of_ne_zero hn) h.time)

theorem ne (t : ℝ) (ht : t ∈ Icc 0 T) : w t ≠ 0 :=
  left_ne_zero_of_mul (h.oriented _ ht).ne'

theorem floor (t : ℝ) (ht : t ∈ Icc 0 T) :
    Real.exp (-T/16) ≤ 128*|w t| := by
  obtain ⟨r,hr,he⟩ := h.middle
  obtain ⟨b,hb,hb'⟩ := growth h.speed h.bound _ _ ht (Ioo_subset_Icc_self hr) h.cont
  have hd : |r-t| ≤ T := abs_le.mpr
    ⟨by linarith only [hr.1,ht.2],by linarith only [hr.2,ht.1]⟩
  have hb₁ : Real.exp b ≤ Real.exp (T/32) :=
    Real.exp_le_exp.mpr (by linarith only [hb.2,hd])
  have hb₂ : T ≤ 32*Real.exp (T/32) := by linarith only [Real.add_one_le_exp (T/32)]
  have hh : 1/4 ≤ T*(Real.exp b*|w t|) := by
    rw [← abs_of_pos (Real.exp_pos b),← abs_mul,← hb',he,abs_div,abs_of_pos h.time,
      mul_div_cancel₀ _ h.time.ne']
    exact h.distance
  have hj := mul_le_mul hb₂ (mul_le_mul_of_nonneg_right hb₁ (abs_nonneg (w t)))
    (by positivity) (by positivity)
  rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity),
    show Real.exp (T/16) = Real.exp (T/32)*Real.exp (T/32) by
      rw [← Real.exp_add]; congr 1; ring]
  linarith only [hh,hj]

theorem covers (hn : y 0 < y T) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < w t :=
  pos_of_mul_pos_left (h.oriented _ ht) (sub_nonneg.mpr hn.le)

theorem monotone (hn : y 0 < y T) : StrictMonoOn y (Icc 0 T) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := w) (convex_Icc _ _)
    (fun t ht => (h.ode t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h.ode t (interior_subset ht)).hasDerivWithinAt)
  exact fun _ ht => h.covers hn _ (interior_subset ht)

end Crosses

end DH5.Track
end
