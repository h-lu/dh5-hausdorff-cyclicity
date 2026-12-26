module

public import Solution.ReferenceDistance

/-! ### Exponential smallness at the simple root of the line polynomial -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

theorem Bad.flat {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} (h : Bad p C)
    (hc : Tendsto c atTop (𝓝 1)) (hl : ∀ᶠ i in atTop, LSimple (p i) (c i)) :
    ∀ᶠ i in atTop, |G (p i) (c i)| ≤
      (2*Real.exp (2/Bottom.a))*Real.exp (-Real.pi/(p i).ε) := by
  obtain ⟨u,hu⟩ := h.cuts
  obtain ⟨_,_,hm⟩ := hu.compared
  filter_upwards [Guide.ready hu hc hl,hm] with i hi hj
  rw [mul_assoc]
  exact hi.flat hj

end DH5.Infinity
end
