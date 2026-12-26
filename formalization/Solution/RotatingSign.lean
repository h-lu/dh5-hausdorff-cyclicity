module

public import Solution.RadialDerivative

/-! ### A one-way crossing is impossible on a periodic image -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem no_down {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (ha : 0 ≤ f a) (hb : f b < 0)
    (hd : ∀ t ∈ Ico a b, f t = 0 → ∀ᶠ s in 𝓝[>] t, 0 ≤ f s) : False := by
  let K := Icc a b ∩ f ⁻¹' Ici 0
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (continuousOn_const (c := (0:ℝ))) hc) inter_subset_left
  have hn : K.Nonempty := ⟨a,⟨le_rfl,hab⟩,ha⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn hn continuousOn_id
  have h₀ : 0 ≤ f t := ht.2
  have h₁ := ht.1.2.lt_of_ne (by rintro rfl; exact hb.not_ge h₀)
  have hs := Ioo_mem_nhdsGT h₁
  have hp : ∀ᶠ s in 𝓝[>] t, 0 ≤ f s := by
    rcases h₀.eq_or_lt with h|h
    · exact hd t ⟨ht.1.1,h₁⟩ h.symm
    have he := (hc t ht.1).eventually (lt_mem_nhds h)
    exact (he.filter_mono (nhdsWithin_le_of_mem
      (show Icc a b ∈ 𝓝[>] t from mem_of_superset hs fun _ hu => ⟨ht.1.1.trans hu.1.le,hu.2.le⟩))).mono
        fun _ hy => le_of_lt hy
  obtain ⟨s,hs,hh⟩ := (hp.and (eventually_mem_set.mpr hs)).exists
  exact hh.1.not_ge (hm (show s ∈ K from ⟨⟨ht.1.1.trans hh.1.le,hh.2.le⟩,hs⟩))

theorem no_periodic_crossing {f : ℝ → ℝ} {a T : ℝ} (hc : Continuous f)
    (ht : 0 < T) (hp : Periodic f T) (ha : f a = 0)
    (hd : ∀ t, f t = 0 → ∃ d > 0, HasDerivAt f d t) : False := by
  have hb := (hp a).trans ha
  obtain ⟨d,hu,h⟩ := hd _ hb
  obtain ⟨b,hh,hb'⟩ := ((before_pos h hu).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT (lt_add_of_pos_right a ht)))).exists
  apply no_down hc.continuousOn hb'.1.le ha.ge (hh.trans_eq hb)
  intro t _ he
  obtain ⟨d,hu,h⟩ := hd t he
  exact (after_pos h hu).mono fun _ hs => he.ge.trans hs.le

theorem same_periodic {X : QuadField} {C D : Orbit} {p : Point} (hc : IsPeriodicOrbit X C)
    (hd : IsPeriodicOrbit X D) (hp : p ∈ C) (hq : p ∈ D) : C = D := by
  obtain ⟨f,_,_,hf,_,rfl,_⟩ := hc
  obtain ⟨g,_,_,hg,_,rfl,_⟩ := hd
  obtain ⟨t,rfl⟩ := hp
  obtain ⟨s,hs⟩ := hq
  have he := quadField_ode_unique_univ (γ₁ := fun x => f (x+t)) (γ₂ := fun x => g (x+s))
    (fun x => (hf (x+t)).comp_add_const x t) (fun x => (hg (x+s)).comp_add_const x s)
    (t₀ := 0) (by simpa using hs.symm)
  ext y
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,(he (x-t)).symm.trans (by rw [sub_add_cancel])⟩,
    by rintro ⟨x,rfl⟩; exact ⟨_,(he (x-s)).trans (by rw [sub_add_cancel])⟩⟩

end DH5
end
