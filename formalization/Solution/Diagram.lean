module

public import Solution.Initial

/-! ### Assembly of the four columns and the uniform rotation law -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

namespace Sweep.Arms
variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}
variable {f : ℝ} {F : Orbit}
variable {I O : ℝ → Orbit}

variable {R : ℝ} (h : A.Arms x f F I O)
include h

theorem diagram (hs : commonSense A.X A.m A.σ) (ha : angles R f (A.lastAngle x))
    (hw : Icc (-R) R ⊆ Icc A.L A.U) :
    DH5.diagram R A.X A.m A.σ f (A.lastAngle x) := by
  obtain ⟨G,hG,hO,hd,hn⟩ := h.outer_break
  obtain ⟨hf,hc,hh,ht⟩ := h.neutral h.eq_one
  have he : coexistence R A.X A.m A.σ = Ioo f (A.lastAngle x) := by
    ext t
    refine ⟨fun hu => (h.exists_two (hw (Ioo_subset_Icc_self hu.1))).mp hu.2,fun hu => ?_⟩
    have hi : t ∈ Ioo (-R) R := ⟨ha.1.trans hu.1,hu.2.trans ha.2.2.2⟩
    exact ⟨hi,(h.exists_two (hw (Ioo_subset_Icc_self hi))).mpr hu⟩
  refine ⟨hs,ha,he,F,I,O,Profile.image A.m G,?_,hf,hc,hh,ht,fun _ hu => h.pairs hu,
    ?_,h.motion,h.inner_fold,h.outer_fold,h.inner_break,hO,
    Profile.jordan hG A.sign (rotated_zero A.zero _) hn,Profile.finite_point hG,hd⟩
  · intro β hb
    have hi := hw (show β ∈ Icc (-R) R from
      ⟨hb.1.le,(hb.2.trans h.width_pos).le.trans ha.2.2.2.le⟩)
    exact h.none ⟨hi.1,hb.2⟩
  intro β hb
  have hi := hw (show β ∈ Icc (-R) R from
    ⟨(ha.1.trans h.width_pos).le.trans hb.1,hb.2.le⟩)
  exact h.alone ⟨hb.1,hi.2⟩
end Sweep.Arms

variable {X : QuadField} {m : Point} {R σ : ℝ}
theorem Room.diagram (h : Room X m R) (hi : initial X m) (hs : commonSense X m σ) :
    ∃ f b, DH5.diagram R X m σ f b := by
  let A := h.sweep hs.1
  have he : A.Y 0 = X := spin_zero _ _
  obtain ⟨C,hc,hm,hμ⟩ := hi.nonattr h.config
  have ho : A.S 0 C := by unfold Sweep.S; rw [he]; exact hs.2 _ ⟨hc.1,hm⟩
  have k := Sweep.locate (h.start_angle hs.1) ho
  obtain ⟨x,f,F,hF,h₁,h₂⟩ := k.bottom (by rw [he]; exact hμ)
  have hf : A.Fold x f F := ⟨hF,h₁⟩
  obtain ⟨I,O,hA⟩ := hf.arms
  have hb : 0 < A.lastAngle x := by
    rcases hf.sides k with ⟨_,_,ht⟩|⟨_,hh,_⟩|⟨hx,_⟩
    · rw [he] at ht; exact (hμ.not_gt ht.2).elim
    · exact hh.trans_lt hf.width_pos
    exact hf.later k hx.le
  obtain ⟨θ,hθ,hθ'⟩ := h.inner σ hs.1
  have hl : A.lastAngle x < R := by
    by_contra! hu
    exact hθ' (hf.nonattr ⟨h₂.trans_lt hθ.1,hθ.2.trans_le hu⟩)
  exact ⟨f,_,hA.diagram hs ⟨hf.lower,h₂,hb,hl⟩ (h.window hs.1)⟩

theorem rotation_law : ∃ R > 0, ∃ η > 0, rotationLaw R η := by
  obtain ⟨R,hr,h⟩ := room_exists
  obtain ⟨M,_,_,hs⟩ := source_continuation
  obtain ⟨η,hη,hh⟩ := eventually_ball (hs.and h)
  refine ⟨R,hr,η,hη,fun X hx => ?_⟩
  obtain ⟨hm,hc⟩ := hh X hx
  refine ⟨_,hm,fun hi => ?_⟩
  obtain ⟨f,b,hd⟩ := (hc _ hm.1).diagram hi (orientation_common hm.1.1)
  exact ⟨hi.spec hm,⟨_,_,_,hd⟩,_,hd.width,fun _ hw => hi.unique hw hd.width⟩

end DH5
end
