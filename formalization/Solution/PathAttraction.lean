module

public import Solution.PathSelect

/-! ### Attraction along every fixed analytic perturbation germ -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

open Pathway Window

theorem analytic_attraction (Y : ℝ → QuadField) (hy : AnalyticAt ℝ Y 0) (hy₀ : Y 0 = base) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ m, localZero (Y t) m → ∀ C, marked (Y t) m C → IsAttracting (Y t) C := by
  obtain ⟨M,hM,ha,hs⟩ := source_continuation
  have hY : Tendsto Y (𝓝[≠] 0) (𝓝 base) := by
    rw [← hy₀]; exact hy.continuousAt.continuousWithinAt
  have hu : ∀ᶠ u in 𝓝[≠] (0:ℝ), source (Y u) (M (Y u)) ∧ ratio (Y u) (M (Y u)) < 1/24 := by
    filter_upwards [hY.eventually hs,hY.eventually local_limits] with u hu hv
    exact hv _ hu.1
  have he : ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ C, marked (Y u) (M (Y u)) C → IsAttracting (Y u) C := by
    by_contra hn
    obtain ⟨t,ht,h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp hn).and_eventually hu)
    have hb (i : ℕ) : ∃ C p B, Trial (Y (t i)) (M (Y (t i))) C p B := by
      obtain ⟨ho,H,hr⟩ := h i
      push Not at ho
      obtain ⟨C,hc,hg⟩ := ho
      obtain ⟨p,B,he⟩ := Reduction.exists_of hc H.1.1 H.2.2.1 hr
      exact ⟨C,p,B,he,le_of_not_gt fun hi => hg ⟨floquetMultiplier_pos hc.1,hi⟩⟩
    choose C p B hd using hb
    obtain ⟨φ,q,hφ,hq⟩ := take_limit hd
    have hm : AnalyticAt ℝ (M ∘ Y) 0 := (show AnalyticAt ℝ M (Y 0) by rwa [hy₀]).comp hy
    exact analytic_exclude hy hy₀ hm (by rw [Function.comp_apply,hy₀,hM]) (ht.comp hφ)
      (C := C ∘ φ) (p := p ∘ φ) (B := B ∘ φ) (fun i => hd (φ i)) hq
  filter_upwards [he,hu] with t ht hm
  intro m hz
  rwa [hm.1.unique hz]

end DH5
end
