module

public import Solution.NearbyExamples

/-! ### Transport of the attaining configurations into the seven-parameter slice -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Seven

structure Compatible (X Y : QuadField) (A : Point → Point) : Prop where
  fixed : seven Y
  inj : Injective A
  localZero_map : ∀ m, localZero X m → localZero Y (A m)
  orbit : ∀ C, IsPeriodicOrbit X C → IsPeriodicOrbit Y (A '' C) ∧
    (∀ m, inside C m ↔ inside (A '' C) (A m)) ∧
    (IsLimitCycle X C ↔ IsLimitCycle Y (A '' C)) ∧
    limitCycleMultiplicity X C = limitCycleMultiplicity Y (A '' C)

theorem reducer : ∃ Y : QuadField → QuadField, Y base = base ∧ AnalyticAt ℝ Y base ∧
    ∀ᶠ X in 𝓝 base, ∃ A, Compatible X (Y X) A := by
  obtain ⟨Y,t,L,w,ha,_,_,_,hb,_,_,_,he⟩ := seven_reduction
  refine ⟨Y,hb,ha,?_⟩
  filter_upwards [he] with X hx
  exact ⟨fun p => t X + L X p,hx.1,fun p q hp => hx.2.1.1 (add_left_cancel hp),
    hx.2.2.2.2.1,hx.2.2.2.2.2⟩

variable {X Y : QuadField} {A : Point → Point} {m : Point} {C : Orbit}

theorem Compatible.mark (h : Compatible X Y A) (hc : marked X m C) :
    marked Y (A m) (A '' C) := by
  obtain ⟨hh,ht,_⟩ := h.orbit C hc.1
  exact ⟨hh,(ht m).mp hc.2⟩

theorem Compatible.pair (h : Compatible X Y A) (hp : hasPair X m) : hasPair Y (A m) := by
  obtain ⟨C,D,hn,hc,hi,hd,hj⟩ := hp
  obtain ⟨_,h₁,h₂,_⟩ := h.orbit C hc.1
  obtain ⟨_,h₃,h₄,_⟩ := h.orbit D hd.1
  exact ⟨A '' C,A '' D,fun he => hn (h.inj.image_injective he),
    h₂.mp hc,(h₁ m).mp hi,h₄.mp hd,(h₃ m).mp hj⟩

theorem Compatible.double (h : Compatible X Y A) (hc : doubleCycle X C) :
    doubleCycle Y (A '' C) := by
  obtain ⟨_,_,h₁,h₂⟩ := h.orbit C hc.1.1
  exact ⟨h₁.mp hc.1,h₂.symm.trans hc.2⟩

theorem one (h : ∃ Y, analyticOne Y) :
    ∃ Y, analyticOne Y ∧ ∀ᶠ t in 𝓝 0, seven (Y t) := by
  obtain ⟨U,hu,ha,hh⟩ := h
  obtain ⟨V,hv,hb,he⟩ := reducer
  have ht : Tendsto U (𝓝 0) (𝓝 base) := hu ▸ ha.continuousAt.tendsto
  refine ⟨V ∘ U,analytic_one (by simp [hu,hv]) ((show AnalyticAt ℝ V (U 0) by rwa [hu]).comp ha) ?_,
    (ht.eventually he).mono fun _ hi => hi.choose_spec.fixed⟩
  filter_upwards [(ht.eventually he).filter_mono nhdsWithin_le_nhds,hh 1 one_pos] with t hx h'
  obtain ⟨m,C,hm,hc,_⟩ := h'
  obtain ⟨A,hA⟩ := hx
  exact ⟨A m,A '' C,hA.localZero_map _ hm.1,hA.mark ((hc.1 _).mpr rfl)⟩

theorem reduce (hp : PairSupply) (ha : ∃ Y, analyticOne Y)
    (hd : ∀ δ > 0, ∃ X m C, ‖X-base‖ < δ ∧ localZero X m ∧ doubleCycle X C ∧ inside C m) :
    SevenParameters := by
  refine ⟨seven_reduction,fun η hη ρ hρ => ?_,one ha⟩
  obtain ⟨V,hv,hb,he⟩ := reducer
  have ht : Tendsto V (𝓝 base) (𝓝 base) := by simpa only [hv] using hb.continuousAt.tendsto
  obtain ⟨δ,hδ,hh⟩ := eventually_ball
    (he.and (ht.eventually ((nearby_marked hρ).and (eventually_mem_set.mpr
      (Metric.ball_mem_nhds base hη)))))
  constructor
  · obtain ⟨X,_,hx,m,hs,hh'⟩ := hp δ hδ 1 one_pos
    obtain ⟨⟨A,hA⟩,hk,hu⟩ := hh X hx
    have hm := hA.localZero_map m hs.1
    obtain ⟨hf,hc,hg⟩ := hk _ hm
    obtain ⟨C,D,ht⟩ := hc.two (hA.pair hh'.has)
    have hC := (ht.2.1 _).mpr (Or.inl rfl)
    have hD := (ht.2.1 _).mpr (Or.inr rfl)
    rw [Metric.mem_ball,dist_eq_norm] at hu
    exact ⟨V X,A m,hA.fixed,⟨not_base hm hC,hu⟩,hf,C,D,ht,hg _ hC,hg _ hD⟩
  obtain ⟨X,m,C,hx,hs,hC,hi⟩ := hd δ hδ
  obtain ⟨⟨A,hA⟩,hk,hu⟩ := hh X hx
  have hm := hA.localZero_map m hs
  obtain ⟨hf,hc,hg⟩ := hk _ hm
  have hC' := hA.mark (show marked X m C from ⟨hC.1.1,hi⟩)
  obtain ⟨ho,hh⟩ := hc.double hC'.2 (hA.double hC)
  rw [Metric.mem_ball,dist_eq_norm] at hu
  exact ⟨V X,A m,A '' C,hA.fixed,⟨not_base hm hC',hu⟩,hf,ho,hA.double hC,hh,hg _ hC'⟩

end DH5.Seven
end
