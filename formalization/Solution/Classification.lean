module

public import Solution.SpinRoom

/-! ### Complete classification in a uniform coefficient neighborhood -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

namespace Room
variable {X : QuadField} {m : Point} {R σ : ℝ} (h : Room X m R) (hs : sense σ)

def sweep (h : Room X m R) (hs : sense σ) : Sweep where
  X := X
  m := m
  σ := σ
  L := -R
  U := (h.outer σ hs).choose
  sign := hs
  zero := h.zero.1
  width := by rw [sub_neg_eq_add]; exact (h.outer σ hs).choose_spec.2.1
  start := h.start _ hs
  stop := (h.outer σ hs).choose_spec.2.2.1
  small := (h.outer σ hs).choose_spec.2.2.2.1
  bend := (h.outer σ hs).choose_spec.2.2.2.2

theorem upper : R < (h.sweep hs).U := (h.outer σ hs).choose_spec.1

theorem window : Icc (-R) R ⊆ Icc (h.sweep hs).L (h.sweep hs).U :=
  Icc_subset_Icc le_rfl (h.upper hs).le

theorem start_angle : (0:ℝ) ∈ Icc (h.sweep hs).L (h.sweep hs).U :=
  h.window hs ⟨neg_nonpos.mpr h.positive.le,h.positive.le⟩

include h
theorem config : configuration X m := by
  have hc := orientation_common h.zero.1
  let A := h.sweep hc.1
  have he : A.Y 0 = X := spin_zero _ _
  have he' : A.S 0 = marked X m := by
    funext C
    change oriented (A.Y 0) m (orientation X m) C = _
    rw [he]
    exact propext ⟨fun h => h.1,hc.2 C⟩
  have hh := Sweep.classes (h.start_angle hc.1)
  rw [he',he] at hh
  exact hh

theorem limits {C : Orbit} (hc : marked X m C) : IsLimitCycle X C := by
  have hh := orientation_common h.zero.1
  have he : (h.sweep hh.1).Y 0 = X := spin_zero _ _
  have h₀ : (h.sweep hh.1).S 0 C := by
    unfold Sweep.S; rw [he]; exact hh.2 _ hc
  exact he ▸ (Sweep.locate (h.start_angle hh.1) h₀).limitCycle
end Room

theorem classification : ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → configuration X m := by
  obtain ⟨R,_,h⟩ := room_exists
  exact h.mono fun X h m hm => (h m hm).config

theorem config_ball : ∃ η > 0, ∀ X : QuadField, ‖X-base‖ < η →
    ∃ m, source X m ∧ configuration X m := by
  obtain ⟨M,_,_,hs⟩ := source_continuation
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp (hs.and classification)
  refine ⟨η,hη,fun X hx => ?_⟩
  obtain ⟨hh,hc⟩ := h (show dist X base < η by rwa [dist_eq_norm])
  exact ⟨_,hh,hc _ hh.1⟩

end DH5
end
