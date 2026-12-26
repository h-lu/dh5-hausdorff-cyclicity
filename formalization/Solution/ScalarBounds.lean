module

public import Solution.Limits

/-! ### One-sided comparison on a compact interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DH5

theorem after_pos {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t) (hp : 0 < d) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [self_mem_nhdsWithin,hs.eventually_const_lt hp] with s h h'
  rw [slope_def_field] at h'
  rw [lt_div_iff₀ (sub_pos.mpr h),zero_mul] at h'
  exact sub_pos.mp h'

theorem before_pos {f : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt f d t) (hp : 0 < d) :
    ∀ᶠ s in 𝓝[<] t, f s < f t := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin,hs.eventually_const_lt hp] with s h h'
  rw [slope_comm,slope_def_field] at h'
  rw [lt_div_iff₀ (sub_pos.mpr h),zero_mul] at h'
  exact sub_pos.mp h'

theorem upper_at_left {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hb : f b < 0)
    (hd : ∀ t ∈ Ico a b, 0 ≤ f t → ∃ d, HasDerivAt f d t ∧ 0 < d) : f a < 0 := by
  by_contra! ha
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  have hnr := ha.trans (hm (left_mem_Icc.mpr hab))
  have hrb := hr.2.lt_of_ne (by rintro rfl; exact hb.not_ge hnr)
  obtain ⟨d,he,hp⟩ := hd r ⟨hr.1,hrb⟩ hnr
  obtain ⟨t,ht,ht'⟩ := ((after_pos he hp).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hrb))).exists
  exact ht.not_ge (hm ⟨hr.1.trans ht'.1.le,ht'.2.le⟩)

theorem nonpos_at_left {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hb : f b ≤ 0)
    (hd : ∀ t ∈ Ico a b, 0 < f t → ∃ d, HasDerivAt f d t ∧ 0 < d) : f a ≤ 0 := by
  by_contra! ha
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  have hnr := ha.trans_le (hm (left_mem_Icc.mpr hab))
  have hrb := hr.2.lt_of_ne (by rintro rfl; exact hnr.not_ge hb)
  obtain ⟨d,he,hp⟩ := hd r ⟨hr.1,hrb⟩ hnr
  obtain ⟨t,ht,ht'⟩ := ((after_pos he hp).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hrb))).exists
  exact ht.not_ge (hm ⟨hr.1.trans ht'.1.le,ht'.2.le⟩)

end DH5
end
