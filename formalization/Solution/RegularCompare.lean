module

public import Solution.VerticalEnd
public import Solution.CoreRegularLimit

/-! ### Derivative ratio and curvature criterion on the right section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane
variable {p : Params} {c K M x C : ℝ} {Γ : Orbit} {d t : Shot} {f g j u : ℝ → ℝ}

theorem regular_compare (hl : Left p c Γ K M d f) (hr : Slide p c 1 K Γ j x t g)
    (ha : Roof p c Γ M (gate p c 1 j) x u) (hp : 0 < deriv u x)
    (he : Core.Bridge p c Γ (-K) K C) (hn : 1 ≤ floquetMultiplier (normalField p) Γ) :
    let y := place p c Γ (-1) M
    let L := deriv u x
    let D := Core.derivative p c Γ (-K) K
    let A := Core.curvature p c Γ (-K) K
    logD g x ≤ logD f y+Real.log D+Real.log L ∧
    (floquetMultiplier (normalField p) Γ = 1 →
      logD g x = logD f y+Real.log D+Real.log L ∧
      (bend g x < A*(deriv f y*L)+bend f y*L+bend u x → positiveBend (normalField p) Γ)) := by
  intro y L D A
  let z := Core.graph p c Γ (-K)
  let F := Core.out p c (-K) K
  have hv := hr.route
  rw [one_mul] at hv
  have hg := hr.endpoint
  rw [one_mul] at hg
  obtain ⟨h₁,h₂,h₃,h₄⟩ := landing hl ha
  have hh : Route (normalField p) (Core.point p c (-K)) (Core.point p c K) ((f ∘ u) x) F := by
    rw [h₂]; exact he.route
  have hcmp : Compare (normalField p) (gate p c 1 j) (Core.point p c K) x (F ∘ (f ∘ u)) g :=
    ⟨hh.comp h₁,hv,by rw [comp_apply,h₂,hg]; exact he.endpoint,hr.neg.ne⟩
  have h₀ : gate p c 1 j x ∈ Γ := hr.entry ▸ hr.arc.orbit _ (left_mem_Icc.mpr hr.arc.duration.le)
  have hi : 0 < Plane.initial (law (coeff p c 1)) j x := by
    obtain ⟨_,_,_,_,h,_,_⟩ := hr.jets
    rw [← hr.first]; exact h.transverse
  obtain ⟨hs,hx⟩ := gate_flux hr.scale.root hr.regular h₀ hi
  obtain ⟨hc,hb⟩ := hcmp.normal rfl hs hr.mark
  have hD : 0 < D := he.pos
  have hN := neg_pos.mpr hl.neg
  have hq := neg_pos.mpr hr.neg
  have hd : deriv (F ∘ (f ∘ u)) x = D*(deriv f y*L) := by
    rw [d_comp hh.1 h₁.1,h₂,h₃]; rfl
  have ho : Real.log (D*(-deriv f y*L)) = logD f y+Real.log D+Real.log L := by
    unfold logD
    rw [Real.log_mul hD.ne' (mul_pos hN hp).ne',Real.log_mul hN.ne' hp.ne']
    ring
  rw [← ho]
  constructor
  · have hh' := hc hn
    rw [hd,le_div_iff_of_neg hr.neg] at hh'
    apply Real.log_le_log hq
    linarith only [hh']
  intro h
  obtain ⟨h₅,h₆⟩ := hb h
  rw [hd] at h₅
  refine ⟨by unfold logD; congr 1; linarith only [h₅],fun h₇ => h₆ (mul_pos hx (sub_pos.mpr ?_))⟩
  rw [bend_comp hh.1 h₁.1 (by rw [h₂]; exact hD.ne')
    (by rw [h₃]; exact mul_ne_zero hl.neg.ne hp.ne'),h₂,h₃,h₄,← add_assoc]
  exact h₇

end DH5.Line
end
