module

public import Solution.WindowGrid

/-! ### Uniform spectral and normalization choices in a rotation neighborhood -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem rotation_nbhd {P : QuadField → Prop} (h : ∀ᶠ X in 𝓝 base, P X) :
    ∃ η > 0, ∀ X : QuadField, ‖X-base‖ < η → ∀ β : ℝ, |β| < η → P (rotate X β) := by
  have hx := rotate_cont.tendsto (base,0)
  rw [rotate_zero] at hx
  obtain ⟨η,hη,ha⟩ := Metric.eventually_nhds_iff.mp (hx.eventually h)
  refine ⟨η,hη,fun X he β hb => ha (y := (X,β)) ?_⟩
  simpa [Prod.dist_eq,dist_eq_norm,max_lt_iff] using And.intro he hb

theorem local_limits :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → source X m ∧ ratio X m < 1/24 := by
  apply (choices_iff (P := localZero) (Q := fun q =>
    source q.1 q.2 ∧ ratio q.1 q.2 < 1/24)).mp
  obtain ⟨hm,hs⟩ := mark_limit choices_fst choices_prop
  exact hs.and ((ratio_tends choices_fst hm).eventually_lt_const (by norm_num))

namespace Window

theorem neighborhood :
    ∃ η > 0, ∀ X : QuadField, ‖X-base‖ < η → ∀ m, localZero X m →
      ∀ β : ℝ, |β| < η → nonattracting (rotate X β) m →
        0 < ratio (rotate X β) m ∧ ratio (rotate X β) m < 1/24 ∧
          ∃ C p B, Trial (rotate X β) m C p B := by
  obtain ⟨η,hη,H⟩ := rotation_nbhd local_limits
  refine ⟨η,hη,?_⟩
  rintro X hx m hm β hb ⟨C,hc,hi,hh⟩
  obtain ⟨hs,hr⟩ := H X hx β hb m (hm.rotate β)
  obtain ⟨p,B,he⟩ := Reduction.exists_of (C := C) ⟨hc.1,hi⟩ hs.1.1 hs.2.2.1 hr
  exact ⟨by rw [ratio_eq he.spec]; exact he.spec.2.2.1,hr,C,p,B,he,hh⟩

abbrev ratios (X : QuadField) (m : Point) (I : Set ℝ) :=
  (fun β => ratio (rotate X β) m) '' I

structure Obstruction (ξ η : ℝ) (X : QuadField) (m : Point) (I : Set ℝ) : Prop where
  small : ‖X-base‖ < η
  localZ : localZero X m
  narrow : 0 < span I ∧ span I ≤ 2*η
  nodes : ∀ j, |pick I j| < η
  trials : ∀ j, ∃ C p B, Trial (rotate X (pick I j)) m C p B
  width : ∀ j, -Real.pi+ξ ≤ ratio (rotate X (pick I j)) m * Real.log (span I)

end Window

end DH5
end
