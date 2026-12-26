module

public import Solution.SevenReduction

/-! ### Detecting pairs, double cycles and single analytic cycles by classification -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m : Point} {C D : Orbit} {ρ : ℝ}

theorem closePair.has (h : closePair X m ρ) : hasPair X m := by
  obtain ⟨C,D,h,_,_⟩ := h
  exact ⟨C,D,h.1,h.2.2.2.1.1,((h.2.1 _).mpr (Or.inl rfl)).2,h.2.2.2.2.2.1.1,
    ((h.2.1 _).mpr (Or.inr rfl)).2⟩

theorem double_ne_simple (h : doubleCycle X C) (hs : simple X C) : False := by
  have he := h.2
  rw [hs.2.1] at he
  norm_num at he

theorem configuration.double (hc : configuration X m) (hm : inside C m)
    (hd : doubleCycle X C) :
    sole (marked X m) C ∧ oneSided X m C := by
  have hi : marked X m C := ⟨hd.1.1,hm⟩
  rcases hc with hh|⟨D,hs,_,hl⟩|⟨D,E,h⟩
  · exact (initial.not_first (.inr ⟨C,hd,hm⟩) hh).elim
  · exact ((hs C).mp hi).symm ▸ And.intro hs hl
  rcases (h.2.1 C).mp hi with rfl|rfl
  · exact (double_ne_simple hd h.2.2.2.1).elim
  exact (double_ne_simple hd h.2.2.2.2.2.1).elim

theorem configuration.two (hc : configuration X m) (hp : hasPair X m) :
    ∃ C D, pair X (marked X m) C D := by
  rcases hc with hh|⟨F,hs,_⟩|h
  · exact (initial.not_first (.inl hp) hh).elim
  · obtain ⟨C,D,hn,hc,hi,hd,hj⟩ := hp
    exact (hn (((hs C).mp ⟨hc.1,hi⟩).trans ((hs D).mp ⟨hd.1,hj⟩).symm)).elim
  exact h

theorem nearby_marked (hρ : 0 < ρ) :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m →
      source X m ∧ configuration X m ∧ ∀ C, marked X m C → gap C < ρ := by
  filter_upwards [uniform_gap ρ hρ,classification] with X hx hc m hm
  obtain ⟨q,hq,hc'⟩ := hx
  have he := hq.unique hm
  subst q
  exact ⟨hq,hc m hm,hc'⟩

theorem nearby_pairs (hρ : 0 < ρ) :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → hasPair X m → closePair X m ρ := by
  filter_upwards [nearby_marked hρ] with X hx m hm ht
  obtain ⟨_,hh,hk⟩ := hx m hm
  obtain ⟨C,D,h⟩ := hh.two ht
  exact ⟨C,D,h,hk _ ((h.2.1 _).mpr (Or.inl rfl)),hk _ ((h.2.1 _).mpr (Or.inr rfl))⟩

theorem analytic_one {Y : ℝ → QuadField} (h : Y 0 = base) (ha : AnalyticAt ℝ Y 0)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ m C, localZero (Y t) m ∧ marked (Y t) m C) :
    analyticOne Y := by
  have ht : Tendsto Y (𝓝[>] 0) (𝓝 base) := by
    rw [← h]; exact ha.continuousAt.continuousWithinAt
  refine ⟨h,ha,fun ρ hρ => ?_⟩
  filter_upwards [ht.eventually (nearby_marked hρ),hh,
    (analytic_attraction Y ha h).filter_mono (nhdsGT_le_nhdsNE _)] with t hy hx hu
  obtain ⟨m,C,hm,hc⟩ := hx
  obtain ⟨hs,hq,hg⟩ := hy m hm
  have hv := hu m hm
  have hk : firstAlternative (Y t) m := by
    by_contra hn
    rcases hq with hh|⟨D,hh,hd,_⟩|⟨D,E,hp⟩
    · exact hn hh
    · have hh' := (hh D).mpr rfl
      exact double_ne_simple hd (simple_of_ne hh'.1 (hv D hh').2.ne)
    exact (hv E ((hp.2.1 E).mpr (Or.inr rfl))).2.not_ge (le_of_lt hp.2.2.2.2.2.2)
  rcases hk with hn|⟨D,hd⟩
  · exact (hn _ hc).elim
  exact ⟨m,D,hs,hd,hg _ ((hd.1 _).mpr rfl)⟩

end DH5
end
