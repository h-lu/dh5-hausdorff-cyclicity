module

public import Solution.SevenChart

/-! ### Analytic reduction preserving every periodic orbit and its multiplicity -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem transport_orbit {X Y : QuadField} {t : Point} {L : Point →L[ℝ] Point} {w : ℝ}
    (hi : Bijective L) (hw : 0 < w)
    (he : ∀ p, Y.eval (t+L p) = w • L (X.eval p)) :
    let A := fun p => t+L p
    ∀ C, IsPeriodicOrbit X C → IsPeriodicOrbit Y (A '' C) ∧
      (∀ m, inside C m ↔ inside (A '' C) (A m)) ∧
      (IsLimitCycle X C ↔ IsLimitCycle Y (A '' C)) ∧
      limitCycleMultiplicity X C = limitCycleMultiplicity Y (A '' C) := by
  let B := LinearEquiv.ofBijective L.toLinearMap hi
  let A := affine t B
  have hY : Y = X.pushforward A w := eq_push he
  rw [hY]
  intro _ C hc
  exact ⟨(QuadField.isPeriodicOrbit_pushforward (A := A) hw).mpr hc,
    fun m => (inside_affine A C m).symm,(QuadField.isLimitCycle_pushforward (A := A) hw).symm,
    (QuadField.limitCycleMultiplicity_pushforward (A := A) hw X C).symm⟩

open Seven in
theorem seven_reduction : sevenReduction := by
  obtain ⟨b,hb,ha,hh⟩ := exists_shift
  obtain ⟨hY,ht,hL,hw,he⟩ := chart ha hb hh
  refine ⟨_,_,_,_,hY,ht,hL,hw,by simp [hb],by simp [hb],by simp [hb],by simp [hb],?_⟩
  filter_upwards [he] with X hx
  obtain ⟨hi,hp,hq,hm⟩ := hx
  exact ⟨slice X _,hi,hp,hq,hm,transport_orbit hi hp hq⟩

theorem not_base {X : QuadField} {m : Point} {C : Orbit}
    (hm : localZero X m) (hc : marked X m C) : 0 < ‖X-base‖ := by
  rw [norm_pos_iff,sub_ne_zero]
  intro he
  subst X
  obtain ⟨M,hM,_,hh⟩ := source_continuation
  have he' := hh.self_of_nhds.unique hm
  rw [hM] at he'
  subst m
  have h := hc.discr hm.1
  norm_num at h

end DH5
end
