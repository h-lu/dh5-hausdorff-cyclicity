module

public import Solution.SingularJordan

/-! ### Initial images determine the orientation and width uniquely -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m : Point} {σ θ R w u : ℝ} {C D : Orbit}

theorem initial.mark (h : initial X m) : ∃ C, marked X m C := by
  rcases h with ⟨C,D,_,hc,hi,_⟩|⟨C,hc,hi⟩
  · exact ⟨C,hc.1,hi⟩
  exact ⟨C,hc.1.1,hi⟩

theorem initial.not_first (h : initial X m) (hh : firstAlternative X m) : False := by
  rcases hh with he|⟨C,hc,hs,_⟩
  · obtain ⟨D,hd⟩ := h.mark
    exact he D hd
  rcases h with ⟨D,E,hn,hd,h₁,he,h₂⟩|⟨D,hd,h₁⟩
  · exact hn (((hc D).mp ⟨hd.1,h₁⟩).trans ((hc E).mp ⟨he.1,h₂⟩).symm)
  have hh := (hc D).mp ⟨hd.1.1,h₁⟩
  have he := hd.2
  rw [hh,hs.2.1] at he
  norm_num at he

theorem initial.nonattr (h : initial X m) (hc : configuration X m) : nonattracting X m := by
  rcases hc with hh|⟨C,hs,hd,_⟩|⟨C,D,hp⟩
  · exact (h.not_first hh).elim
  · have hm := (hs C).mpr rfl
    refine ⟨C,hd.1,hm.2,le_of_not_gt fun hl => ?_⟩
    have he := (simple_of_ne hm.1 hl.ne).2.1
    rw [hd.2] at he
    norm_num at he
  exact ⟨D,hp.2.2.2.2.2.1.1,((hp.2.1 D).mpr (Or.inr rfl)).2,le_of_lt hp.2.2.2.2.2.2⟩

theorem initial.sense_eq (h : initial X m) (ha : commonSense X m σ)
    (hb : commonSense X m θ) : σ = θ := by
  obtain ⟨C,hc⟩ := h.mark
  exact DH5.sense_eq ha.1 hb.1 ((ha.2 _ hc).2 _ hc.south_point) ((hb.2 _ hc).2 _ hc.south_point)

theorem initial.unique (h : initial X m) (hw : width R X m w) (hu : width R X m u) : w = u := by
  obtain ⟨σ,f,b,hs,ha,hc,rfl⟩ := hw
  obtain ⟨θ,g,c,ht,hg,hd,rfl⟩ := hu
  have he := h.sense_eq hs ht
  subst θ
  have hi : f < b := ha.2.1.trans_lt ha.2.2.1
  have hj : g < c := hg.2.1.trans_lt hg.2.2.1
  have h₁ := congrArg sSup (hc.symm.trans hd)
  have h₂ := congrArg sInf (hc.symm.trans hd)
  rw [csSup_Ioo hi,csSup_Ioo hj] at h₁
  rw [csInf_Ioo hi,csInf_Ioo hj] at h₂
  rw [h₁,h₂]

theorem diagram.width {f b : ℝ} (h : diagram R X m σ f b) : DH5.width R X m (b-f) :=
  ⟨σ,f,b,h.1,h.2.1,h.2.2.1,rfl⟩

theorem initial.spec (h : initial X m) (hm : source X m) :
    spectrum X m (tr X m/2) (ratio X m) := by
  obtain ⟨_,hc⟩ := h.mark
  exact spectrum_of_discr hm.1.1 hm.2.2.1.ne' (hc.discr hm.1.1)

end DH5
end
