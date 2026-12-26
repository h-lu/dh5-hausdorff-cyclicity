module

public import Solution.SpectralBound

/-! ### Consequences for fixed germs and for the sharp counts -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem analytic_upper : ∃ ρ > 0, ∀ Y : ℝ → QuadField, AnalyticAt ℝ Y 0 → Y 0 = base →
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
      mass (Y t) ρ ≤ 1 ∧ ∃ m, source (Y t) m ∧ firstAlternative (Y t) m := by
  obtain ⟨ρ,hρ,h⟩ := uniform_iff
  refine ⟨ρ,hρ,fun Y hy hy₀ => ?_⟩
  have ht : Tendsto Y (𝓝 (0:ℝ)) (𝓝 base) := hy₀ ▸ hy.continuousAt.tendsto
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ((ht.eventually
    ((h ρ ⟨hρ,le_rfl⟩).and classification)).and
      (eventually_nhdsWithin_iff.mp (analytic_attraction Y hy hy₀)))
  refine ⟨δ,hδ,fun t h₀ h₁ => ?_⟩
  obtain ⟨⟨⟨m,hm,hu⟩,hc⟩,ha⟩ := hh (show dist t 0 < δ by simpa [Real.dist_eq] using h₁)
  have hk := ha (show t ∈ ({0}ᶜ : Set ℝ) from abs_pos.mp h₀) m hm.1
  have hf : firstAlternative (Y t) m := by
    rcases hc m hm.1 with h|⟨C,hs,hd,_⟩|⟨C,D,hp⟩
    · exact h
    · have hl := hk C ((hs C).mpr rfl)
      have he := (simple_of_ne hd.1.1 hl.2.ne).2.1
      rw [hd.2] at he
      norm_num at he
    have hl := hk D ((hp.2.1 D).mpr (Or.inr rfl))
    exact (hl.2.not_ge (le_of_lt hp.2.2.2.2.2.2)).elim
  exact ⟨(mass_enclosed hu).trans hf.enclosed_le,m,hm,hf⟩

def PairSupply : Prop :=
  ∀ η > 0, ∀ ρ > 0, ∃ X : QuadField, 0 < ‖X - base‖ ∧ ‖X - base‖ < η ∧
    ∃ m, source X m ∧ closePair X m ρ

theorem closePair.lower {X : QuadField} {m : Point} {ρ : ℝ} (hp : closePair X m ρ) :
    2 ≤ mass X ρ ∧ 2 ≤ count X ρ := by
  classical
  obtain ⟨C,D,h,hc,hd⟩ := hp
  have hh : ∀ E ∈ ({C,D} : Finset Orbit), IsLimitCycle X E ∧ gap E < ρ := by
    intro E he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨h.2.2.2.1.1,hc⟩
    exact ⟨h.2.2.2.2.2.1.1,hd⟩
  constructor
  · refine le_iSup₂_of_le ({C,D} : Finset Orbit) hh ?_
    rw [Finset.sum_insert (by simp [h.1]),Finset.sum_singleton,h.2.2.2.1.2.1,h.2.2.2.2.2.1.2.1]
    norm_num
  rw [← encard_pair h.1,count]
  exact encard_le_encard fun E he => hh E (by simpa using he)

theorem sharp_count (hp : PairSupply) (ha : ∃ Y, analyticOne Y) : TheoremA := by
  refine ⟨⟨uniform_upper.1,?_⟩,⟨uniform_upper.2,?_⟩,config_ball,hp,analytic_upper,ha⟩
  · rintro n ⟨η,hη,ρ,hρ,h⟩
    obtain ⟨X,_,hx,m,_,hh⟩ := hp η hη ρ hρ
    exact ENat.natCast_le_natCast.mp (show (↑(2:ℕ) : ℕ∞) ≤ ↑n from
      hh.lower.1.trans (h X hx))
  rintro n ⟨η,hη,ρ,hρ,h⟩
  obtain ⟨X,_,hx,m,_,hh⟩ := hp η hη ρ hρ
  exact ENat.natCast_le_natCast.mp (show (↑(2:ℕ) : ℕ∞) ≤ ↑n from
    hh.lower.2.trans (h X hx))

end DH5
end
