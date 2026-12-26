module

public import Solution.RegularEnd
public import Solution.ZeroTest
public import Solution.ZeroBend
public import Solution.LowerLine

/-! ### The endpoint alternatives and the neutral return jet -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem Line.Along.good {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ}
    (e : Line.Along p C c) (hh : Line.High p C) :
    ∀ᶠ i in atTop, Line.Good (p i) (c i) (C i) := by
  refine all_ultra fun l hl => ?_
  obtain ⟨b,a,H,z,k,s⟩ := Line.Core.select_series e hl
  by_cases hr : Line.Core.Regular b a H
  · obtain ⟨rfl,rfl,rfl⟩ := hr
    exact Line.Regular.good s hh
  exact s.nonlinear hh hr

theorem line_tests : LineTests := by
  intro p C q hp hq hm
  have e : Sequence p C q := ⟨hp,fun i => (hm i).1,hq⟩
  have hh : Line.High p C := fun i => (hm i).2
  rcases e.endpoint hh with rfl|rfl
  · have u : Infinity.Bad p C := ⟨e,hh⟩
    exact ⟨Or.inl ⟨rfl,u.zeroTest⟩,u.neutral⟩
  obtain ⟨c,hc⟩ := Line.along e
  have h := hc.good hh
  exact ⟨Or.inr ⟨rfl,hc.oneTest (h.mono fun _ hi => hi.1)⟩,h.mono fun _ hi => hi.2⟩

end DH5
end
