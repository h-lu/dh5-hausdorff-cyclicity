module

public import Solution.BottomBounds

/-! ### Vanishing distortion along the lower passage -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom
open intervalIntegral

def major (p : Params) (C : Orbit) (t : ℝ) := var p C t/speed p t (W C t)

def change (p : Params) (C : Orbit) (t : ℝ) :=
  var p C t*(FW p t (W C t)*speed p t (W C t)-drift p t (W C t))/speed p t (W C t)^2

def distortion (p : Params) (C : Orbit) :=
  ∫ t in -a..a, FWW p t (W C t)*var p C t

variable {p : Params} {C : Orbit} {t : ℝ}

theorem major_deriv (h : marked (normalField p) 0 C) (t : ℝ) :
    HasDerivAt (major p C) (change p C t) t := by
  convert! (var_deriv h t).div (drift_deriv (pos h.2 _) (deriv h t)) (speed_pos h t).ne' using 1
  unfold change; ring

theorem continuous_change (h : marked (normalField p) 0 C) : Continuous (change p C) := by
  have hc := (envelope h).continuous
  have hv := continuous_iff_continuousAt.mpr fun t => (var_deriv h t).continuousAt
  have h₁ := cont_speed h
  have h₂ := cont_FW h
  have h₃ := cont_F h
  have hn (t) := (pos h.2 t).ne'
  have hn₂ (t) := pow_ne_zero 2 (hn t)
  have h₄ : Continuous (fun t => drift p t (W C t)) := by unfold drift dg g; fun_prop
  apply Continuous.div _ _ (fun t => pow_ne_zero 2 (speed_pos h t).ne') <;> fun_prop

theorem continuous_FWW (h : marked (normalField p) 0 C) :
    Continuous (fun t => FWW p t (W C t)*var p C t) := by
  have hc := (envelope h).continuous
  have hv := continuous_iff_continuousAt.mpr fun t => (var_deriv h t).continuousAt
  have h₂ := cont_FW h
  have h₃ := cont_F h
  have hn₂ (t) := pow_ne_zero 2 (pos h.2 t).ne'
  have hn₃ (t) := pow_ne_zero 3 (pos h.2 t).ne'
  apply Continuous.mul _ hv
  apply Continuous.div _ (cont_speed h) (fun t => (speed_pos h t).ne')
  unfold g; fun_prop

theorem Small.FWW_bounds (h : Small p C) (ht : t ∈ Icc (-a) a) :
    0 ≤ FWW p t (W C t)*speed p t (W C t)^2 ∧
    FWW p t (W C t)*speed p t (W C t)^2 ≤ 48*size p := by
  obtain ⟨hs,hg,hl,hq,hq',_⟩ := h.speeds ht
  obtain ⟨_,h₁,h₂⟩ := h.relative ht
  have hd := speed_pos h.orbit t
  have hv := (h.bounds t ht).2
  have ha := size_nonneg p
  have hb := mul_le_mul (neg_le_neg h₁) hl hg.le (by norm_num)
  have hc := mul_le_mul (mul_le_mul hv.2.le hs hd.le (by norm_num)) hq' hq.le (by norm_num)
  have hm : 0 < -(FW p t (W C t)*speed p t (W C t)) := by linarith only [h₂]
  rw [FWW,show -2*g p t/W C t^3 = -2*(g p t/W C t^3) by ring,
    sq (speed p t (W C t)),← mul_assoc,div_mul_cancel₀ _ hd.ne']
  constructor
  · linarith only [mul_pos hm hg,mul_pos (mul_pos hv.1 hd) hq]
  linarith only [hb,hc]

theorem Small.change_bound (h : Small p C) (ht : t ∈ Icc (-a) a) :
    FWW p t (W C t)*var p C t ≤ -(96*size p)*change p C t := by
  have hv := var_pos p C t
  obtain ⟨hd,_,hw⟩ := h.relative ht
  have hb := (h.FWW_bounds ht).2
  have hs := speed_pos h.orbit t
  rw [change,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hr : FW p t (W C t)*speed p t (W C t)-drift p t (W C t) ≤ -1/2 := by
    linarith only [hw,(abs_le.mp hd).1]
  linarith only [mul_le_mul_of_nonneg_left hb hv.le,
    mul_le_mul_of_nonneg_left hr (mul_nonneg (size_nonneg p) hv.le)]

theorem Small.distortion_bound (h : Small p C) :
    0 ≤ distortion p C ∧ distortion p C ≤ (96*(2/a^2))*size p := by
  have ha := a_pos
  have ha' := neg_le_self ha.le
  have hc := continuous_change h.orbit
  constructor
  · apply integral_nonneg ha'
    intro t ht
    have hd := speed_pos h.orbit t
    exact mul_nonneg (nonneg_of_mul_nonneg_left (h.FWW_bounds ht).1 (sq_pos_of_pos hd))
      (var_pos p C t).le
  have hc' : Continuous (fun t => -(96*size p)*change p C t) := continuous_const.mul hc
  refine (integral_mono_on ha' ((continuous_FWW h.orbit).intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _) (fun _ ht => h.change_bound ht)).trans ?_
  rw [integral_const_mul,integral_eq_sub_of_hasDerivAt (fun t _ => major_deriv h.orbit t)
    (hc.intervalIntegrable _ _)]
  have h₀ : 0 ≤ major p C a := (div_pos (var_pos _ _ _) (speed_pos h.orbit _)).le
  have h₁ : major p C (-a) ≤ 2/a^2 := by
    rw [major,var,integral_same,Real.exp_zero,div_le_div_iff₀ (speed_pos h.orbit _)
      (sq_pos_of_pos ha)]
    linarith only [h.speed_start]
  linarith only [mul_le_mul_of_nonneg_left h₁ (size_nonneg p),mul_nonneg (size_nonneg p) h₀]

theorem distortion_zero {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    Tendsto (fun i => distortion (p i) (C i)) atTop (𝓝 0) := by
  have hd := (small h).mono fun _ hi => hi.distortion_bound
  exact squeeze_zero' (hd.mono fun _ hi => hi.1) (hd.mono fun _ hi => hi.2)
    (by simpa only [mul_zero] using! (size_zero h).const_mul (96*(2/a^2)))

end DH5.Bottom
end
