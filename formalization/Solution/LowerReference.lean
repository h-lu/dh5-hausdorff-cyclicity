module

public import Solution.ReferenceVertical

/-! ### Uniform comparison with a reference line through the slow lower turn -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Bottom

theorem upper_at_end {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hd : ∀ t ∈ Ioc a b, 0 < f t → ∃ d, HasDerivAt f d t ∧ d < 0) :
    f b ≤ 0 := by
  by_contra! hb
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  have hp := hb.trans_le (hm (right_mem_Icc.mpr hab))
  have hh := hr.1.lt_of_ne (by rintro rfl; exact hp.not_ge ha)
  obtain ⟨d,he,hn⟩ := hd r ⟨hh,hr.2⟩ hp
  obtain ⟨t,ht,ht'⟩ := ((before_pos he.neg (neg_pos.mpr hn)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hh))).exists
  exact (neg_lt_neg_iff.mp ht).not_ge (hm ⟨ht'.1.le,ht'.2.le.trans hr.2⟩)

theorem confine {a b H : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (ha : |f a| ≤ H) (hh : ∀ t ∈ Icc a b, H < |f t| → d t * f t < 0) :
    |f b| ≤ H := by
  have hH := (abs_nonneg _).trans ha
  apply le_of_sq_le_sq _ hH
  rw [sq_abs,← sub_nonpos]
  have hv (t) (ht : t ∈ Icc a b) : HasDerivAt (fun s => f s ^ 2 - H^2) (2*f t*d t) t := by
    simpa using! ((hd _ ht).fun_pow 2).sub_const (H^2)
  refine upper_at_end (f := fun s => f s ^ 2 - H^2) hab
    (fun t ht => (hv _ ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [sub_nonpos,← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
  intro t ht hp
  have hs : H < |f t| := by
    by_contra! hh
    have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at he
    exact hp.not_ge (sub_nonpos.mpr he)
  have hu := Ioc_subset_Icc_self ht
  exact ⟨_,hv _ hu,by linarith only [hh _ hu hs]⟩

variable {p : Params} {c : ℝ}

theorem low_error (h : LSimple p c) (hp : Gate p) (hj : J p c ≤ 2)
    (hn : ∀ t ∈ Icc (-a) a, 1/2 ≤ N p c t) (hi : low p c (-a) ∈ inputs) :
    |T p (low p c (-a))-low p c a| ≤ 8*|G p c| := by
  obtain ⟨φ,hφ⟩ := crossing hp hi
  let w (t) := φ t (low p c (-a))
  have he : T p (low p c (-a)) = w a := hφ.germ.eq_of_nhds
  rw [he]
  have hd (t) (ht : t ∈ Icc (-a) a) : HasDerivAt (fun s => w s-low p c s)
      (F p t (w t)-J p c*c) t := by
    simpa only [mul_one] using! (hφ.solution (interval.symm ▸ ht)).sub
      ((((hasDerivAt_id' t).const_mul c).const_add 1).const_mul (J p c))
  apply confine ordered hd
  · simp [w,hφ.same]
  intro t ht ht'
  have hb : Box p t (w t) := hφ.box _ (interval.symm ▸ ht)
  have hs := hb.speed hp ht
  have hx := hb.2.2.trans (mul_le_mul_of_nonneg_left (fast_bound hp ht hb.pos) (by norm_num))
  have h₀ : 0 < w t*speed p t (w t) := mul_pos hb.pos hs
  have h₁ : t^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((abs_le.mpr ht).trans (by norm_num [a]))
  let v := w t-low p c t
  have hv : 8*|G p c| < |v| := ht'
  have hv' := (show 0 ≤ 8*|G p c| by positivity).trans_lt hv
  rw [bottom h hb.pos hs,div_mul_eq_mul_div,div_lt_iff₀ h₀,zero_mul]
  have hy : J p c*G p c*t^2*v ≤ 2*|G p c| * |v| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (J_pos h),abs_of_nonneg (sq_nonneg t)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_of_le_one_right (mul_nonneg (J_pos h).le (abs_nonneg _)) h₁).trans
      (mul_le_mul_of_nonneg_right hj (abs_nonneg _))
  change ((f p t (w t)-N p c t)*v+J p c*G p c*t^2)*v < 0
  have hh := mul_lt_mul_of_pos_right hv hv'
  rw [← sq,sq_abs] at hh
  linarith only [hy,hh,mul_le_mul_of_nonneg_right hx (sq_nonneg v),
    mul_le_mul_of_nonneg_right (hn t ht) (sq_nonneg v),sq_nonneg v]

end DH5.Guide
end
