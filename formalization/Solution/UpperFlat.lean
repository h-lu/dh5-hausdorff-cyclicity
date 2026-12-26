module

public import Solution.UpperSpeed

/-! ### Flatness at the negative slope section and exclusion of projective roots -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Upper

open Track Chart

variable {p : Params} {C : Orbit} {b : ℝ} {d : Shot} {N : ℕ}

theorem Estimate.g (h : Estimate p C b d N) {s : ℝ} (hs : s ∈ Icc d.pos 1) :
    0 < Bottom.g p s ∧ B p s ≤ 2*Bottom.g p s := by
  obtain ⟨hf,hb,_⟩ := h.bounds s hs
  have he : B p s * f p s 0 = Bottom.g p s := by
    rw [eq_B,div_mul_cancel₀ _ (by linarith only [hf.1])]
  constructor
  · rw [← he]; exact mul_pos hb (by linarith only [hf.1])
  linarith only [he,mul_lt_mul_of_pos_left hf.1 hb]

theorem Estimate.direction (h : Estimate p C b d N) :
    (∀ s ≥ r d, 0 < G p s) ∧ (∀ s ≤ -1, G p s < 0) := by
  have hh : d.pos < 0 := h.location.2.trans (by norm_num)
  have hp : 0 < r d := neg_pos.mpr (inv_lt_zero.mpr hh)
  constructor
  · intro s hs
    have hs' := hp.trans_le hs
    have hm : -s⁻¹ ∈ Icc d.pos (1:ℝ) := by
      have hl := inv_anti₀ hp hs
      simp only [r,inv_neg,inv_inv] at hl
      exact ⟨by linarith only [hl],by linarith only [inv_pos.mpr hs']⟩
    have hg := (h.g hm).1
    rw [g_eq p (neg_ne_zero.mpr (inv_ne_zero hs'.ne')),inv_neg,inv_inv,neg_neg] at hg
    exact pos_of_mul_pos_right hg (by linarith only [pow_pos (inv_pos.mpr hs') 3])
  intro s hs
  have hs' : s < 0 := hs.trans_lt (by norm_num)
  have hn := neg_pos.mpr (inv_lt_zero.mpr hs')
  have hm : -s⁻¹ ∈ Icc d.pos (1:ℝ) := by
    have hl := inv_anti₀ (show (0:ℝ) < 1 by norm_num) (show 1 ≤ -s by linarith)
    rw [inv_neg,inv_one] at hl
    exact ⟨hh.le.trans hn.le,hl⟩
  have hg := (h.g hm).1
  rw [g_eq p hn.ne',inv_neg,inv_inv,neg_neg,neg_mul,neg_pos] at hg
  exact neg_of_mul_neg_right hg (by positivity)

theorem Estimate.height (h : Estimate p C b d N) (hc : marked (normalField p) 0 C)
    (s : ℝ) (hs : s ∈ Icc d.pos 1) :
    V C (-1) ≤ W C b * (16*N*Bottom.g p s)^N := by
  have hw := pos hc.2 b
  have hv := recover hc.2 hw 1
  rw [one hc] at hv
  rw [← hv]
  apply mul_le_mul_of_nonneg_left _ hw.le
  obtain ⟨_,hp,he⟩ := h.bounds s hs
  exact he.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left (h.g hs).2 (Nat.cast_nonneg (α := ℝ) N)]) N)

theorem Estimate.start (h : Estimate p C b d N) (hc : marked (normalField p) 0 C) :
    V C (-1) ≤ W C b * (128*N*G p (r d))^N := by
  have hn : d.pos < 0 := h.location.2.trans (by norm_num)
  have hh := h.height hc _ (left_mem_Icc.mpr (hn.le.trans zero_le_one))
  rw [g_eq p hn.ne] at hh
  have hG := h.direction.1 _ le_rfl
  have hh' : -d.pos^3 ≤ 8 := by
    have hd := pow_le_pow_left₀ (neg_nonneg.mpr hn.le)
      (show -d.pos ≤ 2 by linarith only [h.location.1]) 3
    linarith only [hd]
  have hp : 0 < -d.pos^3 := by linarith only [pow_pos (neg_pos.mpr hn) 3]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (pos hc.2 _).le)
  change (16*N*(-d.pos^3*G p (r d)))^N ≤ _
  apply pow_le_pow_left₀ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh' (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hG.le)]

theorem Estimate.last (h : Estimate p C b d N) (hc : marked (normalField p) 0 C) :
    V C (-1) ≤ W C b * (16*N*(-G p (-1)))^N := by
  have hh := h.height hc 1 (right_mem_Icc.mpr (h.location.2.le.trans (by norm_num)))
  simpa [g_eq p one_ne_zero] using hh

end DH5.Upper
end
