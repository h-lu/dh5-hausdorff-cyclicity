module

public import Solution.RotatingSign

/-! ### Strict separation of the images for two physical angles -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X Y : QuadField} {m p v : Point} {σ α β : ℝ} {C D : Orbit}

theorem signed_det (hs : sense σ) (ha : α < β) (hb : β-α < Real.pi) (hp : X.eval p ≠ 0) :
    0 < σ * det2 ((rotate X (σ*α)).eval p) ((rotate X (σ*β)).eval p) := by
  rw [rotate_eval,rotate_eval]
  convert mul_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha) hb) (sizeSq_pos hp) using 1
  rcases hs with rfl|rfl <;> simp only [det2,turnVec,Real.sin_sub,sizeSq,one_mul,
    neg_one_mul,Real.cos_neg,Real.sin_neg] <;> ring

theorem turns.nonzero (h : turns X m σ p) : X.eval p ≠ 0 := by
  intro he
  simp [turns,det2,he] at h

theorem oriented.separate (hs : sense σ) (hz : X.eval m = 0) (ha : α < β) (hb : β-α < Real.pi)
    (hc : oriented (rotate X (σ*α)) m σ C) (hd : oriented (rotate X (σ*β)) m σ D) :
    Disjoint C D := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hm : (rotate X (σ*β)).eval m = 0 := by rw [rotate_eval,hz,turnVec_zero]
  have hr := hd.1.profile hm
  obtain ⟨γ,T,hT,hγ,hhh,hc',_⟩ := hc.1.1
  subst C
  obtain ⟨a,rfl⟩ := hp
  have hcc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  apply no_periodic_crossing (f := fun t => rad D m (γ t-m)-1) (a := a)
    ((hr.cont.comp (hcc.sub continuous_const)).sub continuous_const) hT
    (fun t => by simp only [hhh t]) (sub_eq_zero.mpr (hd.1.level hq))
  intro t he
  have hl := sub_eq_zero.mp he
  have hq' := hd.1.level_iff.mp hl
  have hk : Profile.vel (rotate X (σ*β)) m (rad D m) (γ t-m) = (rotate X (σ*β)).eval (γ t) := by
    rw [Profile.vel,hl,lifted_eq hm one_pos]; simp
  have hu := hd.2 _ hq'
  unfold turns at hu
  have hv : X.eval (γ t) ≠ 0 := by
    intro hf
    apply (hd.2 _ hq').nonzero
    rw [rotate_eval,hf,turnVec_zero]
  have han : Profile.ang (rotate X (σ*β)) m (rad D m) (γ t-m) ≠ 0 := by
    rw [Profile.ang,hk]
    exact right_ne_zero_of_mul (ne_of_gt hu)
  refine ⟨_,?_,(hr.derivative ((hγ t).sub_const m) han).sub_const 1⟩
  rw [Profile.N,hl,one_mul,Profile.ang,hk,← mul_div_mul_left _ _ (left_ne_zero_of_mul hu.ne')]
  exact div_pos (signed_det hs ha hb hv) hu

end DH5
end
