module

public import Solution.LeftExterior

/-! ### The cuts on one orbit and their projected endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Track

structure Cuts where
  b : ℝ
  t : ℝ
  w : ℝ
  s : ℝ
  top : Shot
  out : Shot
  z : ℝ → ℝ
  deriving Inhabited

namespace Cuts

def r (u : Cuts) := Upper.r u.top
def l (u : Cuts) := Left.l u.out
def lower (u : Cuts) := u.z ∘ Finite.slope
def leave (u : Cuts) (C : Orbit) := Left.flight C u.s u.out
def enter (u : Cuts) (p : Params) (C : Orbit) := through p C u.b u.t u.top
def X (u : Cuts) := Real.log u.s

end Cuts

structure Joined (p : Params) (C : Orbit) (u : Cuts) : Prop where
  front : Upper.Passage p C u.b u.top
  reverse : Finite.Leg p C u.b u.z
  estimate : Upper.Estimate p C u.b u.top 1
  center : Center p C u.t (G p u.r)
  exit : Left.Passage p C u.t u.w u.s u.out
  floor : Bottom.factor p ≤ u.w

structure Series (p : ℕ → Params) (C : ℕ → Orbit) (u : ℕ → Cuts) : Prop where
  data : IncomingData p C (Cuts.b ∘ u) (Cuts.t ∘ u) (Cuts.top ∘ u) (Cuts.z ∘ u)
  small : Tendsto (Cuts.w ∘ u) atTop (𝓝 0)
  joined : ∀ᶠ i in atTop, Joined (p i) (C i) (u i)

theorem Bad.cuts {p : ℕ → Params} {C : ℕ → Orbit} (h : Bad p C) :
    ∃ u, Series p C u := by
  obtain ⟨b,t,d,z,hi⟩ := h.incoming
  obtain ⟨v,hv,hh⟩ := hi.reserve
  obtain ⟨w,s,hw,hs⟩ := hv.outlet_floor hh
  obtain ⟨e,he⟩ := Left.passages h.toSequence hw (hs.mono fun _ hi => hi.2)
  refine ⟨fun i => ⟨b i,v i,w i,s i,d i,e i,z i⟩,hv,hw,?_⟩
  filter_upwards [hv.top,hv.leg,Upper.estimate h.toSequence hv.right.limit hv.top one_pos,
    hv.bounds,he,hs] with i h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆.1⟩

namespace Joined

variable {p : Params} {C : Orbit} {u : Cuts} (h : Joined p C u)
include h

theorem orbit : marked (normalField p) 0 C := h.exit.outlet.orbit

theorem t_lt : u.t < u.l := h.exit.above
theorem pos : 0 < u.l := h.center.pos.trans h.t_lt
theorem upper : u.l ≤ 4 := by
  have ht : u.l ≤ 2*u.s := h.exit.location.2
  linarith only [ht,h.exit.outlet.upper]

theorem right (r : ℝ) (hr : u.r ≤ r) : 0 < G p r := h.estimate.direction.1 _ hr
theorem left (s : ℝ) (hs : s ≤ u.l) : G p s < 0 := by
  rcases le_total s (-1) with h₁|h₁
  · exact h.estimate.direction.2 _ h₁
  rcases le_total s u.t with h₂|h₂
  · exact (h.center.sign _ ⟨h₁,h₂⟩).sign
  exact h.exit.negative ⟨h₂,hs⟩

theorem order : u.l < u.r := lt_of_not_ge fun hl =>
  (h.left _ le_rfl).not_ge (h.right _ hl).le

theorem sharp : 0 < G p u.r := h.right _ le_rfl
theorem far : 0 < -G p u.l := neg_pos.mpr (h.left _ le_rfl)
theorem close : u.s/2 ≤ u.l ∧ u.l ≤ 2*u.s := h.exit.location
theorem outlet : Outlet p C u.t u.w u.s := h.exit.outlet

theorem arc :
    Route (normalField p) (Upper.start (Upper.W C u.b)) (LogSlope.point u.t)
      u.b (u.enter p C) ∧ u.enter p C u.b = LogSlope.value C u.t :=
  through_route h.orbit h.front h.center.pos

end Joined

end DH5.Infinity
end
