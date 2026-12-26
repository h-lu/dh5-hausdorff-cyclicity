module

public import Solution.BoundedSlopes
public import Solution.TailSign

/-! ### A common upper estimate on both signed charts -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

def Estimate (p : Params) (C : Orbit) (α w K : ℝ) :=
  ∀ s u, Hit C s u → score p α w s u ≤ K

theorem estimate {ι : Type*} {l : Filter ι} {p : ι → Params} {C : ι → Orbit}
    {q a : ℝ} {c d : ι → ℝ} {x y : ℝ}
    (h : Family l p C q a c d x y) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ (α : ι → ℝ) (w K : ℝ), 0 < w ∧ ∀ᶠ i in l, Estimate (p i) (C i) (α i) w K := by
  obtain ⟨α,b,hb,hα,he⟩ := h.weight hq.1
  let w := min 1 b / 8
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : 4*w < 1 := by unfold w; linarith only [min_le_left (1:ℝ) b]
  have hw₂ : 3*w < b := by unfold w; linarith only [min_le_right (1:ℝ) b,hb]
  let F (i : ι) (z : ℝ × ℝ) := score (p i) (α i) w z.1 z.2
  let A (i : ι) (z : ℝ × ℝ) := Hit (C i) z.1 z.2
  suffices ∃ K, ∀ᶠ i in l, ∀ z, A i z → F i z ≤ K from
    ⟨α,w,this.choose,hw,this.choose_spec.mono fun _ hi s u => hi (s,u)⟩
  apply bounded_tail
  intro g hg hu
  let s (z : ι × ℝ × ℝ) := z.2.1
  let u (z : ι × ℝ × ℝ) := z.2.2
  have h' := h.comp hg
  rcases finite_or_infinite g s with ⟨t,ht⟩|ht
  · exact bounded_slopes (u := u) h' hq (hα.comp hg) (fun hx => hg.eventually (he hx)) ht hu
  exact unbounded_slopes (u := u) h' hw hw₁ hw₂ (hα.comp hg) ht hu

end DH5.Chart
end
