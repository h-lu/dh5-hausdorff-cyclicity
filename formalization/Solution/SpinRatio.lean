module

public import Solution.SpinSpectrum

/-! ### A uniform difference estimate and the vanishing signed-angle logarithmic error -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem ratio_sq (X : QuadField) (m : Point) :
    ratio X m ^ 2 = max (4*jac X m-tr X m^2) 0 / tr X m^2 := by
  rw [ratio,div_pow,Real.sq_sqrt',sq_abs]

theorem ratio_aux {a b j h : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hj : j ≤ 2) (hh : 0 ≤ h) (hd : a^2-b^2 ≤ 28*h) :
    max (4*j-b^2) 0 / b^2 ≤ max (4*j-a^2) 0 / a^2 + 224*h := by
  have ha' : 1 ≤ a^2 := one_le_pow₀ ha
  have hb' : 1 ≤ b^2 := one_le_pow₀ hb
  have hap : 0 < a^2 := zero_lt_one.trans_le ha'
  have hbp : 0 < b^2 := zero_lt_one.trans_le hb'
  rcases le_total (4*j-b^2) 0 with hn|hn
  · rw [max_eq_right hn,zero_div]
    exact add_nonneg (div_nonneg (le_max_right _ _) hap.le) (by positivity)
  rw [max_eq_left hn]
  apply le_trans _ (add_le_add_left (div_le_div_of_nonneg_right (le_max_left _ _) hap.le) _)
  rw [div_add',div_le_div_iff₀ hbp hap]
  · have ht : 4*j*(a^2-b^2) ≤ 8*(28*h) :=
      (mul_le_mul_of_nonneg_left hd (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hg := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha' hb') hh
    linarith only [ht,hg]
  exact hap.ne'

theorem TraceBox.ratio_bound {X : QuadField} {m : Point}
    (h : TraceBox X m) {β : ℝ} (hb : |β| ≤ 1/8) :
    ratio (rotate X β) m ^ 2 ≤ ratio X m ^ 2 + 224*|β| := by
  obtain ⟨ha,hb⟩ := h.squares hb
  rw [ratio_sq,ratio_sq,jac_rotate]
  exact ratio_aux (by linarith [h.lo]) ha h.det (abs_nonneg _) hb

theorem log_error (c : ℝ) :
    Tendsto (fun t : ℝ => Real.sqrt (c*t)*Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2)).const_mul (Real.sqrt c)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.sqrt_mul' _ (show 0 ≤ t from le_of_lt ht),Real.sqrt_eq_rpow t]
  ring

end DH5
end
