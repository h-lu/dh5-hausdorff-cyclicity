module

public import Solution.ShotSmooth

/-! ### Comparison with a variable exponential factor along a scalar shot -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

open Line.Core

variable {a b : ℝ} {u v g h : ℝ → ℝ}

theorem no_rise (hab : a ≤ b) (ha : u a ≤ 0)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt u d t ∧ (0 < u t → d ≤ 0)) : u b ≤ 0 := by
  let v := fun t => Real.exp (-t)*u t
  have hh (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ d, HasDerivAt v d t ∧ (0 < v t → d < 0) := by
    obtain ⟨d,hu,hp⟩ := hd t ht
    refine ⟨_,((hasDerivAt_id' t).neg.exp).mul hu,fun hx => ?_⟩
    dsimp only [v,Pi.neg_apply] at *
    have hz := hp (pos_of_mul_pos_right hx (Real.exp_pos _).le)
    linarith only [hx,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-t)).le hz]
  by_contra! hb
  have hv : ContinuousOn v (Icc a b) := fun _ ht =>
    (hh _ ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hv
  have hp : 0 < v t := (mul_pos (Real.exp_pos _) hb).trans_le (hm (right_mem_Icc.mpr hab))
  have ha' : a < t := ht.1.lt_of_ne (by
    rintro rfl; exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ha))
  obtain ⟨d,hh',hn⟩ := hh t ht
  obtain ⟨s,hs,hv⟩ := ((before_pos hh'.neg (neg_pos.mpr (hn hp))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha'))).exists
  exact (neg_lt_neg_iff.mp hs).not_ge (hm ⟨hv.1.le,hv.2.le.trans ht.2⟩)

theorem no_escape (hab : a ≤ b) (ha : u a ≤ 0)
    (hd : ∀ t ∈ Icc a b, ∃ d r, HasDerivAt u d t ∧ HasDerivAt g r t ∧
      (0 < u t → d ≤ r*u t)) : u b ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (-(g b)))
  refine no_rise (u := fun t => Real.exp (-(g t))*u t) hab
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ha) ?_
  intro t ht
  obtain ⟨d,r,hu,hg,hh⟩ := hd t ht
  refine ⟨_,hg.neg.exp.mul hu,fun hp => ?_⟩
  have hk := hh (pos_of_mul_pos_right hp (Real.exp_pos _).le)
  simp only [Pi.neg_apply]
  linarith only [mul_le_mul_of_nonneg_left hk (Real.exp_pos (-(g t))).le]

theorem shield (hab : a ≤ b) (ha : |u a| ≤ v a)
    (hd : ∀ t ∈ Icc a b, ∃ α r d w, HasDerivAt u (α*u t+r) t ∧
      HasDerivAt v d t ∧ HasDerivAt g w t ∧ α ≤ w ∧ α*v t+|r| ≤ d) :
    |u b| ≤ v b := by
  rw [abs_le]
  constructor
  · apply neg_le.mp
    apply sub_nonpos.mp
    refine no_escape (u := fun t => -u t-v t) (g := g) hab
      (sub_nonpos.mpr ((neg_le_abs _).trans ha)) ?_
    intro t ht
    obtain ⟨α,r,d,w,hu,hv,hg,hw,hh⟩ := hd t ht
    exact ⟨_,w,hu.neg.sub hv,hg,fun hp => by
      linarith only [neg_le_abs r,hh,mul_le_mul_of_nonneg_right hw hp.le]⟩
  apply sub_nonpos.mp
  refine no_escape (u := fun t => u t-v t) (g := g) hab
    (sub_nonpos.mpr ((le_abs_self _).trans ha)) ?_
  intro t ht
  obtain ⟨α,r,d,w,hu,hv,hg,hw,hh⟩ := hd t ht
  exact ⟨_,w,hu.sub hv,hg,fun hp => by
    linarith only [le_abs_self r,hh,mul_le_mul_of_nonneg_right hw hp.le]⟩

theorem growth (hab : a ≤ b) (ha : 0 ≤ u a)
    (hd : ∀ t ∈ Icc a b, ∃ α l r, HasDerivAt u (α*u t) t ∧
      HasDerivAt g l t ∧ HasDerivAt h r t ∧ l ≤ α ∧ α ≤ r) :
    u a * Real.exp (g b-g a) ≤ u b ∧ u b ≤ u a * Real.exp (h b-h a) := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ u t := by
    apply neg_nonpos.mp
    refine no_escape (u := -u) (g := h) ht.1 (neg_nonpos.mpr ha) ?_
    intro s hs
    obtain ⟨α,l,r,hu,_,hh,_,hr⟩ := hd s ⟨hs.1,hs.2.trans ht.2⟩
    refine ⟨_,_,hu.neg,hh,fun hx => ?_⟩
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_right hr hx.le
  constructor
  · have he : u a*Real.exp (-g a) ≤ u b*Real.exp (-g b) := by
      apply inc (f := fun t => u t*Real.exp (-g t)) hab
      intro t ht
      obtain ⟨α,l,r,hu,hg,_,hl,_⟩ := hd t ht
      refine ⟨_,hu.mul hg.neg.exp,?_⟩
      simp only [Pi.neg_apply]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (hp t ht))
        (Real.exp_pos (-g t)).le]
    rwa [← mul_le_mul_iff_left₀ (Real.exp_pos (-g b)),mul_assoc,← Real.exp_add,
      show g b-g a+-g b = -g a by ring]
  have he : u b*Real.exp (-h b) ≤ u a*Real.exp (-h a) := by
    apply dec (f := fun t => u t*Real.exp (-h t)) hab
    intro t ht
    obtain ⟨α,l,r,hu,_,hh,_,hr⟩ := hd t ht
    refine ⟨_,hu.mul hh.neg.exp,?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (hp t ht))
      (Real.exp_pos (-h t)).le]
  rwa [← mul_le_mul_iff_left₀ (Real.exp_pos (-h b)),mul_assoc,← Real.exp_add,
    show h b-h a+-h b = -h a by ring]

end DH5.Three
end
