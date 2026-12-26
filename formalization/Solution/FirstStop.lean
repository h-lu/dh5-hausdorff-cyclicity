module

public import Solution.LaneFrame

/-! ### First encounters with a level in a positive continuous clock -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem positive_clock {g : ℝ → ℝ} (hg : Continuous g) {m : ℝ} (hm : 0 < m)
    (hp : ∀ t, m ≤ g t) :
    ∃ c : ℝ ≃o ℝ, c 0 = 0 ∧ ∀ t, HasDerivAt c (g t) t := by
  let f := fun t => ∫ s in (0:ℝ)..t, g s
  have h0 : f 0 = 0 := by simp [f]
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hs : StrictMono f := strictMono_of_hasDerivAt_pos hd (fun t => hm.trans_le (hp t))
  have h₁ : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/m),eventually_ge_atTop 0] with x h h'
    linarith only [(div_le_iff₀ hm).mp h,Line.Sky.rise h' (fun s _ => hd s)
      (fun s _ => hp s),h0]
  have h₂ : Tendsto f atBot atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot (b/m),eventually_le_atBot 0] with x h h'
    linarith only [(le_div_iff₀ hm).mp h,Line.Sky.rise h' (fun s _ => hd s)
      (fun s _ => hp s),h0]
  exact ⟨hs.orderIsoOfSurjective f ((continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt).surjective h₁ h₂),h0,hd⟩

theorem first_below {x : ℝ → ℝ} {b T : ℝ} (hc : Continuous x)
    (h₀ : b < x 0) (ht : 0 ≤ T) (he : x T < b) :
    ∃ s > 0, x s = b ∧ ∀ r ∈ Ico 0 s, b < x r := by
  let A := Icc 0 T ∩ x ⁻¹' Iic b
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Iic.preimage hc)) inter_subset_left
  obtain ⟨s,hs,hm⟩ := hk.exists_isMinOn ⟨T,⟨ht,le_rfl⟩,he.le⟩ continuousOn_id
  have hl : ∀ r ∈ Ico 0 s, b < x r := by
    intro r hr
    exact lt_of_not_ge fun hi => hr.2.not_ge (hm (show r ∈ A from
      ⟨⟨hr.1,hr.2.le.trans hs.1.2⟩,hi⟩))
  have hh : x s ≤ b := hs.2
  obtain ⟨r,hr,hx⟩ := intermediate_value_Icc' hs.1.1 hc.continuousOn ⟨hh,h₀.le⟩
  have hsr := hr.2.eq_or_lt.resolve_right (fun h => (hl r ⟨hr.1,h⟩).ne hx.symm)
  subst r
  exact ⟨s,hs.1.1.lt_of_ne (by rintro rfl; exact h₀.not_ge hh),hx,hl⟩

theorem wider {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, P s) :
    ∃ l u, l < a ∧ b < u ∧ ∀ s ∈ Icc l u, P s := by
  obtain ⟨l,hl,hu,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h a (left_mem_Icc.mpr hab))
  obtain ⟨r,hr,hs,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h b (right_mem_Icc.mpr hab))
  obtain ⟨a',ha,h₁⟩ := exists_between hu.1
  obtain ⟨b',hb,h₂⟩ := exists_between hs.2
  refine ⟨a',b',h₁,hb,?_⟩
  intro s hi
  rcases le_total s a with he|he
  · exact hv ⟨ha.trans_le hi.1,he.trans_lt hu.2⟩
  rcases le_total b s with hf|hf
  · exact ht ⟨hs.1.trans_le hf,hi.2.trans_lt h₂⟩
  exact (h s ⟨he,hf⟩).self_of_nhds

end DH5
end
