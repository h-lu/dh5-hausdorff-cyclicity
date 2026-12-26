module

public import Solution.Diagram

/-! ### The physical interval of repellers and the smallness of its entire width -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m : Point} {R σ f b w η : ℝ}

theorem diagram.nonattr (h : diagram R X m σ f b) {t : ℝ} (ht : t ∈ Ioo f b) :
    nonattracting (spin X σ t) m := by
  obtain ⟨_,_,_,_,I,O,_,_,_,_,_,_,hp,_⟩ := h
  have hh := hp t ht
  exact ⟨O t,hh.2.2.2.2.2.1.1,((hh.2.1 _).mpr (Or.inr rfl)).1.2,le_of_lt hh.2.2.2.2.2.2⟩

structure IntervalAt (X : QuadField) (m : Point) (a b : ℝ) : Prop where
  start : a ≤ 0
  stop : 0 ≤ b
  pos : a < b
  cycles : ∀ t ∈ Ioo a b, nonattracting (rotate X t) m

theorem diagram.window (h : diagram R X m σ f b) :
    ∃ u v, IntervalAt X m u v ∧ b-f = v-u := by
  have hh := h.2.1.2.1
  have hp := h.2.1.2.2.1
  rcases h.1.1 with rfl|rfl
  · exact ⟨f,b,⟨hh,hp.le,hh.trans_lt hp,fun _ ht => by simpa [spin] using h.nonattr ht⟩,rfl⟩
  refine ⟨-b,-f,⟨by linarith,by linarith,by linarith,fun t ht => ?_⟩,by ring⟩
  simpa [spin] using h.nonattr (show -t ∈ Ioo f b from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)

theorem rotationLaw.window (h : rotationLaw R η) (hx : ‖X-base‖ < η) (hm : localZero X m)
    (hi : initial X m) (hw : width R X m w) :
    0 < ratio X m ∧ ∃ u v, IntervalAt X m u v ∧ w = v-u := by
  obtain ⟨q,hq,hh⟩ := h X hx
  have he := hq.unique hm
  subst q
  obtain ⟨hs,⟨_,_,_,hd⟩,_⟩ := hh hi
  exact ⟨hs.2.2.1,by rw [hi.unique hw hd.width]; exact hd.window⟩

theorem IntervalAt.angle {a t : ℝ} (h : IntervalAt X m a b) (ht : t ∈ Ioo a b) :
    |t| < b-a := abs_lt.mpr ⟨by linarith only [h.stop,ht.1],by linarith only [h.start,ht.2]⟩

theorem IntervalAt.small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ∀ a b, IntervalAt X m a b → b-a < δ := by
  obtain ⟨r,hr,ha,_,_,hh⟩ := gap_scale δ hδ
  filter_upwards [hh] with X hx m hm a b h
  obtain ⟨u,hu,h₁⟩ := hx m hm r (by linarith) (by linarith)
  obtain ⟨v,hv,h₂⟩ := hx m hm (-2*r) (by linarith) (by linarith)
  have ht : b ≤ u := le_of_not_gt fun hl => h₁ (h.cycles _ ⟨by linarith [h.start,hu.1],hl⟩)
  have ht' : v ≤ a := le_of_not_gt fun hl => h₂ (h.cycles _ ⟨hl,by linarith [h.stop,hv.2]⟩)
  linarith [hu.2,hv.1]

end DH5
end
