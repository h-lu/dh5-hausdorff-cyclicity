module

public import Solution.SweepFold

/-! ### Single choices of the attracting and repelling branches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}
variable {f : ℝ} {F : Orbit}
variable {I O : ℝ → Orbit}

structure Arms (A : Sweep) (x f : ℝ) (F : Orbit) (I O : ℝ → Orbit) : Prop extends A.Fold x f F where
  inner : ∀ α ∈ Ioc f A.U, A.S α (I α) ∧ span (I α) A.m < x
  outer : ∀ α ∈ Ioo f (A.lastAngle x), A.S α (O α) ∧ x < span (O α) A.m

theorem Fold.arms (h : A.Fold x f F) : ∃ I O, A.Arms x f F I O := by
  choose! I hI using fun α (hα : α ∈ Ioc f A.U) => h.mk_left hα
  choose! O hO using fun α (hα : α ∈ Ioo f (A.lastAngle x)) => h.mk_right hα
  exact ⟨I,O,h,hI,hO⟩

namespace Arms
variable (h : A.Arms x f F I O)
include h

theorem contained (ha : α ∈ Ioo f (A.lastAngle x)) : α ∈ Ioc f A.U :=
  ⟨ha.1,ha.2.le.trans h.end_le⟩

theorem left_mark (ha : α ∈ Ioc f A.U) : A.Mark (span (I α) A.m) α (I α) :=
  locate ⟨h.lower.le.trans ha.1.le,ha.2⟩ (h.inner _ ha).1

theorem right_mark (ha : α ∈ Ioo f (A.lastAngle x)) : A.Mark (span (O α) A.m) α (O α) :=
  locate ⟨h.lower.le.trans ha.1.le,(h.contained ha).2⟩ (h.outer _ ha).1

theorem pairs (ha : α ∈ Ioo f (A.lastAngle x)) : pair (A.Y α) (A.S α) (I α) (O α) :=
  (h.left_mark (h.contained ha)).pair_of (h.right_mark ha)
    ((h.inner _ (h.contained ha)).2.trans (h.outer _ ha).2)

theorem alone (ha : α ∈ Icc (A.lastAngle x) A.U) : single (A.Y α) (A.S α) (I α) := by
  have hi := h.width_pos.trans_le ha.1
  have hl : α ∈ Ioc f A.U := ⟨hi,ha.2⟩
  have k := h.left_mark hl
  have ht := h.down_angle k (h.inner _ hl).2
  refine ⟨fun D => ⟨fun hd => ?_,fun he => he.symm ▸ k.cycle⟩,k.hyperbolic ht.2.ne,ht⟩
  have l := locate k.angle hd
  have hh : span D A.m < x := lt_of_not_ge fun he => (h.later l he).not_ge ha.1
  exact l.equal_stable k (h.down_angle l hh) ht

theorem left_order (ha : α ∈ Ioc f A.U) (hb : β ∈ Ioc f A.U) (hab : α < β) :
    span (I β) A.m < span (I α) A.m := by
  have k := h.left_mark ha
  have l := h.left_mark hb
  rcases lt_trichotomy (span (I β) A.m) (span (I α) A.m) with ht|ht|ht
  · exact ht
  · rw [ht] at l
    exact (hab.ne (k.eq l).1).elim
  exact (hab.not_ge (h.falling l (h.inner _ hb).2.le k ht).le).elim

theorem right_order (ha : α ∈ Ioo f (A.lastAngle x)) (hb : β ∈ Ioo f (A.lastAngle x))
    (hab : α < β) : span (O α) A.m < span (O β) A.m := by
  have k := h.right_mark ha
  have l := h.right_mark hb
  rcases lt_trichotomy (span (O α) A.m) (span (O β) A.m) with ht|ht|ht
  · exact ht
  · rw [ht] at k
    exact (hab.ne (k.eq l).1).elim
  exact (hab.not_ge (h.rising l (h.outer _ hb).2.le k ht).le).elim

theorem motion : DH5.motion A.m f (A.lastAngle x) I O := by
  intro v hv
  refine ⟨fun t => (rad (I t) A.m v)⁻¹,fun t => (rad (O t) A.m v)⁻¹,?_,?_,?_⟩
  · intro t ht
    have hi := (h.left_mark (h.contained ht)).cycle.1
    have ho := (h.right_mark ht).cycle.1
    exact ⟨rad_radius hi hv,rad_radius ho hv,hi.ray_cmp ho (h.pairs ht).2.2.1 hv⟩
  · intro a ha b hb hab
    have k := h.left_mark (h.contained ha)
    have l := h.left_mark (h.contained hb)
    exact l.cycle.1.ray_cmp k.cycle.1 (l.nested k
      (h.left_order (h.contained ha) (h.contained hb) hab)) hv
  intro a ha b hb hab
  have k := h.right_mark ha
  have l := h.right_mark hb
  exact k.cycle.1.ray_cmp l.cycle.1 (k.nested l (h.right_order ha hb hab)) hv

theorem exists_two (ha : α ∈ Icc A.L A.U) :
    (∃ C D, C ≠ D ∧ A.S α C ∧ A.S α D) ↔ α ∈ Ioo f (A.lastAngle x) := by
  constructor
  · rintro ⟨C,D,hn,hc,hd⟩
    rcases lt_trichotomy α f with h'|rfl|h'
    · exact (h.none ⟨ha.1,h'⟩ C hc).elim
    · have hh := (h.neutral h.eq_one).1
      exact (hn (((hh C).mp hc).trans ((hh D).mp hd).symm)).elim
    refine ⟨h',lt_of_not_ge fun he => ?_⟩
    have hh := (h.alone ⟨he,ha.2⟩).1
    exact hn (((hh C).mp hc).trans ((hh D).mp hd).symm)
  intro h'
  exact ⟨_,_,(h.pairs h').1,(h.inner _ (h.contained h')).1,(h.outer _ h').1⟩
end Arms

end DH5.Sweep
end
