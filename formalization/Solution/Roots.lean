module

public import Solution.RootCoefficients

/-! ### Lemma 2.3 for every real projective representative -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
open Pre

theorem projective_roots : ProjectiveRoots := by
  intro p hp h
  obtain ⟨C,hC,hg⟩ := good_tail hp h
  obtain ⟨K,hK,hb⟩ := hp.2.2
  refine ⟨?_,hg.mono fun _ h' => h'.finiteDirections,?_⟩
  · have bound : IsBoundedUnder (· ≤ ·) atTop (fun n => |(p n).a₀|) := by
      refine ⟨K*12+12^2+12^3, ?_⟩
      rw [eventually_map]
      filter_upwards [hg,hb] with n hn hk
      exact hn.intercept hk.2.1
    obtain ⟨R,hR⟩ := bound.bddAbove_range
    exact ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun n => (hR (mem_range_self n)).trans (le_max_left _ _)⟩
  intro ζ hζ
  have hm : Tendsto (fun n => margin (p n) (C n)) atTop (𝓝 0) := by
    simpa only [margin,abs_zero,mul_zero,add_zero] using
      ((hC.const_mul 2).add (hp.small.2.2.2.abs.const_mul 12)).add (hp.2.1.const_mul 3)
  have ht : Tendsto (fun t : ℝ => (K+5)*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuousAt_const.mul (continuousAt_id.pow 2) :
      ContinuousAt (fun t : ℝ => (K+5)*t^2) 0).continuousWithinAt.tendsto
  obtain ⟨t,⟨ht₁,ht₂⟩,ht₃⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
      (ht.eventually (gt_mem_nhds hζ))).exists
  filter_upwards [hg,hb,hC.eventually (gt_mem_nhds (show 0 < t^3 by positivity)),
    hm.eventually (gt_mem_nhds hζ)] with n hn hk hs hr
  have hc := hn.coeff hK hk.2.2.2 ht₁ ht₂ (le_of_lt hs)
  change (K+5)*t^2 < ζ at ht₃
  exact ⟨⟨by linarith only [ht₃,hc.1],by linarith only [ht₃,hc.2]⟩,hn.locate hr⟩
end DH5
end
