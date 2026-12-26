module

public import Solution.ChartFamily

/-! ### Support inequalities imply differentiability of radial graphs -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

def Envelope (f v : ℝ → ℝ) := ∀ s t, f s + v s*(t-s) ≤ f t

namespace Envelope
variable {f v : ℝ → ℝ} (h : Envelope f v)
include h

theorem monotone : Monotone v := by
  intro s t hst
  rcases hst.eq_or_lt with he|he
  · exact le_of_eq (congrArg v he)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  linarith only [h s t,h t s]

theorem bounds {s t : ℝ} (hst : s < t) :
    v s ≤ slope f s t ∧ slope f s t ≤ v t := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hst),div_le_iff₀ (sub_pos.mpr hst)]
  constructor <;> linarith only [h s t,h t s]

theorem convex : ConvexOn ℝ univ f := by
  refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_univ,?_⟩
  intro s t r _ _ hst htr
  simpa only [slope_def_field] using (h.bounds hst).2.trans (h.bounds htr).1

theorem lip {K : ℝ} (hk : ∀ s, |v s| ≤ K) (s t : ℝ) :
    |f s-f t| ≤ K*|s-t| := by
  have he (x y : ℝ) : f x - f y ≤ K*|x-y| := by
    have h' : |v x*(x-y)| ≤ K*|x-y| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hk x) (abs_nonneg _)
    linarith only [h x y,(abs_le.mp h').2]
  have h' := he t s
  rw [abs_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith only [h'],he s t⟩

theorem continuous : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hh (s : ℝ) (hs : s ∈ Icc (t-1) (t+1)) :
      |v s| ≤ |v (t-1)|+|v (t+1)| := by
    have h₁ := (neg_abs_le _).trans (h.monotone hs.1)
    have h₂ := (h.monotone hs.2).trans (le_abs_self _)
    rw [abs_le]
    exact ⟨by linarith only [h₁,abs_nonneg (v (t+1))],h₂.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  have ht := hh t (by constructor <;> linarith)
  apply tendsto_sum_zero (tendsto_const_nhds (x := f t))
  apply abs_bound_zero (f := fun s => (|v (t-1)|+|v (t+1)|)*|s-t|)
  · simpa using! ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 t) (𝓝 t)).sub_const t).abs.const_mul
      (|v (t-1)|+|v (t+1)|)
  filter_upwards [Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1)] with s hs
  have h₁ := mul_le_mul_of_nonneg_right (hh s hs) (abs_nonneg (s-t))
  have h₂ := mul_le_mul_of_nonneg_right ht (abs_nonneg (s-t))
  rw [← abs_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h s t,h t s,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem deriv (hc : Continuous v) (s : ℝ) : HasDerivAt f (v s) s := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine (hc.continuousWithinAt (s := Iio s) (x := s)).tendsto.squeeze'
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_comm]
      exact (h.bounds ht).1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_comm]
    exact (h.bounds ht).2
  refine tendsto_const_nhds.squeeze' (hc.continuousWithinAt (s := Ioi s) (x := s)).tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h.bounds ht).1
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.bounds ht).2

end Envelope
end DH5
end
