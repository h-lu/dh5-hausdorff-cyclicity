module

public import Solution.Validation

/-! ### Inverting a regular scalar coordinate through both endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem invert_arc {a b : ℝ} {q F : ℝ → ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, ∀ᶠ z in 𝓝 s, HasDerivAt q (F z) z ∧ 0 < F z) :
    q a < q b ∧ ∃ x : ℝ → ℝ, x (q a) = a ∧ x (q b) = b ∧
      ∀ t ∈ Icc (q a) (q b), x t ∈ Icc a b ∧ q (x t) = t ∧ HasDerivAt x (F (x t))⁻¹ t := by
  obtain ⟨l,l',hl,hl'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd a (left_mem_Icc.mpr hab.le))
  obtain ⟨r',r,hr,hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd b (right_mem_Icc.mpr hab.le))
  have h (s) (hs : s ∈ Ioo l r) : HasDerivAt q (F s) s ∧ 0 < F s := by
    rcases lt_or_ge s a with ha|ha
    · exact hl' (show s ∈ Ioo l l' from ⟨hs.1,ha.trans hl.2⟩)
    rcases le_or_gt s b with hb|hb
    · exact (hd s ⟨ha,hb⟩).self_of_nhds
    exact hr' (show s ∈ Ioo r' r from ⟨hr.1.trans hb,hs.2⟩)
  have hs : Icc a b ⊆ Ioo l r := Icc_subset_Ioo hl.1 hr.2
  have hc : ContinuousOn q (Ioo l r) :=
    fun z hz => (h z hz).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn q (Ioo l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc
    intro z hz
    obtain ⟨he,hp⟩ := h z (interior_subset hz)
    rwa [he.deriv]
  have ha := hs (left_mem_Icc.mpr hab.le)
  have hb := hs (right_mem_Icc.mpr hab.le)
  let x := invFunOn q (Ioo l r)
  have hi : LeftInvOn x q (Ioo l r) := hm.injOn.leftInvOn_invFunOn
  refine ⟨hm ha hb hab,x,hi ha,hi hb,?_⟩
  intro t ht
  obtain ⟨s,h₀,rfl⟩ := intermediate_value_Icc hab.le (hc.mono hs) ht
  have hh := hs h₀
  have hc' : ContinuousAt x (q s) := by
    rw [ContinuousAt,hi hh]
    intro U hu
    obtain ⟨u,v,huv,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hu (isOpen_Ioo.mem_nhds hh))
    obtain ⟨u',hu₁,hu₂⟩ := exists_between huv.1
    obtain ⟨v',hv₁,hv₂⟩ := exists_between huv.2
    have hsub' : Icc u' v' ⊆ U ∩ Ioo l r := (Icc_subset_Ioo hu₁ hv₂).trans hsub
    have hsub'' := hsub'.trans inter_subset_right
    have hu' := hsub'' (left_mem_Icc.mpr (hu₂.trans hv₁).le)
    have hv' := hsub'' (right_mem_Icc.mpr (hu₂.trans hv₁).le)
    apply mem_of_superset (Icc_mem_nhds (hm hu' hh hu₂) (hm hh hv' hv₁))
    intro y hy
    obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc (hu₂.trans hv₁).le (hc.mono hsub'') hy
    exact show x (q z) ∈ U by rw [hi (hsub'' hz)]; exact (hsub' hz).1
  have hd' := (h _ (show x (q s) ∈ Ioo l r by rwa [hi hh]))
  refine ⟨by rwa [hi hh],by rw [hi hh],HasDerivAt.of_local_left_inverse hc' hd'.1 hd'.2.ne' ?_⟩
  obtain ⟨u,hu,hu'⟩ := exists_between hh.1
  obtain ⟨v,hv,hv'⟩ := exists_between hh.2
  have hu₁ : u ∈ Ioo l r := ⟨hu,hu'.trans hh.2⟩
  have hv₁ : v ∈ Ioo l r := ⟨hh.1.trans hv,hv'⟩
  have hp := hc.surjOn_uIcc hu₁ hv₁
  rw [uIcc_of_le (hm hu₁ hv₁ (hu'.trans hv)).le] at hp
  exact (eventually_mem_set.mpr (Icc_mem_nhds (hm hu₁ hh hu') (hm hh hv₁ hv))).mono
    fun _ hy => hp.rightInvOn_invFunOn hy

end DH5
end
