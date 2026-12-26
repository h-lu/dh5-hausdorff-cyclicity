module

public import Solution.ExampleBand

/-! ### Reduction to closed trajectories from the three-root family -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def Examples : Prop := ∀ k > Real.pi, ∃ (a b τ c₁ : ℝ) (c : ℝ → ℝ),
  exampleParameters k a b τ ∧ b < c₁ ∧ c₁ < 1 ∧
  (∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ C, marked (exampleField a b τ c₁ ε) m₀ C) ∧
  Tendsto c (𝓝[>] 0) (𝓝 1) ∧ Band k (fun ε => exampleField a b τ (c ε) ε)

theorem obstruction {R k : ℝ} {Y : ℝ → QuadField} (h0 : Y 0 = base)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), exampleBand R k ε 1 1 (Y ε)) : ¬ AnalyticAt ℝ Y 0 := by
  intro ha
  obtain ⟨ε,he,hc⟩ := (h.and ((analytic_attraction Y ha h0).filter_mono
    (nhdsGT_le_nhdsNE _))).exists
  obtain ⟨C,D,hh,_⟩ := he.pair
  exact (hc _ he.2.1.1 D ((hh.2.1 _).mpr (.inr rfl))).2.not_ge hh.2.2.2.2.2.2.le

theorem attain (h : Examples) : Attainment := by
  obtain ⟨R,hr,η,hη,hl⟩ := rotation_law
  refine Supply.attain (R := R) ?_ hr hη hl
  intro k hk
  obtain ⟨a,b,τ,c₁,c,hh,hb,hc,ho,ht,hp⟩ := h k hk
  have hu := fun {η' ρ} (hx : 0 < η') (hy : 0 < ρ) =>
    bands hr hη hl (Real.pi_pos.trans hk) ht hp hx hy
  exact ⟨a,b,τ,c₁,c,hh,hb,hc,analytic_one (at_zero ..) (analytic ..)
    (ho.mono fun _ hi => ⟨_,_,zero ..,hi.choose_spec⟩),ht,limit ht a b τ,
    obstruction (at_zero ..) (hu one_pos one_pos),
    fun _ hx _ hy => (ht.eventually_const_lt (hb.trans hc)).and (hu hx hy)⟩

end DH5.Three
end
