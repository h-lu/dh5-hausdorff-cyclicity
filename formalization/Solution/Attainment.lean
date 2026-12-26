module

public import Solution.Tuning

/-! ### Attainment, the two sharp theorems and the seven-parameter unfolding -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem Three.examples : Three.Examples := by
  intro k hk
  obtain ⟨S⟩ := Three.exists_setup hk
  obtain ⟨B,η,h⟩ := S.range
  obtain ⟨c₁,hb,hc,ho⟩ := h.single
  obtain ⟨c,ht,hp⟩ := h.selection
  exact ⟨Three.a,S.L.b,S.L.τ,c₁,c,S.margin.params,hb,hc,ho,ht,hp⟩

/-- Attaining the bounds with a simultaneous band and a fold on the same family. -/
theorem attainment : Attainment := Three.attain Three.examples

/-- Both exact Hausdorff counts, the local classification and the fixed-germ result. -/
theorem theoremA : TheoremA := attainment.count

/-- The complete diagram, logarithmic rate and exponential consequences. -/
theorem theoremB : TheoremB := attainment.law

/-- Analytic reduction and realization within the prescribed seven-parameter family. -/
theorem seven_parameters : SevenParameters := attainment.seven

end DH5
end
