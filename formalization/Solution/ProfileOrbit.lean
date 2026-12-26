module

public import Solution.ProfileClock

/-! ### A finite regular profile is precisely the gauge of an oriented periodic orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Profile

variable {X : QuadField} {m v : Point} {σ : ℝ} {R : Point → ℝ}
variable (h : Profile X m R) (hf : Full X m σ R)

theorem eval_eq (hz : X.eval m = 0) (hr : 0 < R v) :
    X.eval (atRay m R v) = (R v^2)⁻¹ • vel X m R v := by
  rw [vel,lifted_eq hz hr,inv_smul_smul₀ (by positivity)]
  rfl

include hf in
theorem turning (hz : X.eval m = 0) (hv : v ≠ 0) :
    turns X m σ (atRay m R v) := by
  obtain ⟨hr,ha⟩ := hf v hv
  rw [turns,eval_eq hz hr,atRay,add_sub_cancel_left,det_scale,mul_left_comm]
  exact mul_pos (by positivity) ha

include h hf
theorem periodic (hs : sense σ) (hz : X.eval m = 0) : IsPeriodicOrbit X (orbit m R) := by
  let v := fun t => compass (lap σ t)
  let A := fun t => atRay m R (v t)
  let τ := fun t => σ*(2*Real.pi)*(R (v t)/ang X m R (v t))
  have hv : Continuous v := compass_cont.comp (by unfold lap; fun_prop)
  have hr (t) := (hf _ (compass_ne (lap σ t))).1
  have ha (t) : ang X m R (v t) ≠ 0 :=
    right_ne_zero_of_mul (hf _ (compass_ne (lap σ t))).2.ne'
  have hc : Continuous τ :=
    continuous_const.mul ((h.cont.comp hv).div (h.ang_cont.comp hv) ha)
  rw [← h.lap_image hs]
  apply periodic_clock (A := A) hc.continuousOn
  · intro t _
    have hh : 0 < σ*ang X m R (v t) := (hf _ (compass_ne _)).2
    rw [show τ t = (2*Real.pi*R (v t)) / (σ*ang X m R (v t)) by
      unfold τ; rcases hs with rfl|rfl <;> ring]
    exact div_pos (mul_pos (by positivity) (hr _)) hh
  · intro t _
    have hl : HasDerivAt (lap σ) (σ*(2*Real.pi)) t := by
      simpa only [mul_one] using! (hasDerivAt_id' t).const_mul (σ*(2*Real.pi))
    simpa only [smul_smul] using! (h.curve_d hz (hr t) (ha t)).scomp t hl
  · have hl : v 1 = v 0 := by
      dsimp [v,lap]
      rcases hs with rfl|rfl <;> simp [compass]
    exact congrArg (atRay m R) hl
  have h₁ : v 0 = (1,0) := by simp [v,lap,compass]
  obtain ⟨t,ht,r,hr',he⟩ := lap_range hs down_ne
  refine ⟨t,ht,fun h₀ => ?_⟩
  have hu : (v t).1 = 0 := by
    have he' := congrArg Prod.fst he
    exact (mul_eq_zero.mp (show r*(v t).1 = 0 from he')).resolve_left hr'.ne'
  have he' := congrArg Prod.fst (add_left_cancel (show m+_ = m+_ from h₀))
  change (R (v t))⁻¹ * (v t).1 = (R (v 0))⁻¹ * (v 0).1 at he'
  have hk : 0 < R (v 0) := hr 0
  rw [h₁] at hk he'
  simp [hu] at he'
  exact hk.ne he'

theorem oriented_orbit (hs : sense σ) (hz : X.eval m = 0) :
    oriented X m σ (orbit m R) := by
  refine ⟨marked_by_heights (h.periodic hf hs hz) ?_,?_⟩
  · intro n hn
    have hn' : n ≠ 0 := by rintro rfl; simp at hn
    refine ⟨_,h.ray_mem hn',?_⟩
    rw [atRay,add_sub_cancel_left,form_smul]
    apply mul_pos (inv_pos.mpr (hf _ hn').1)
    simpa [form,sizeSq,pow_two] using sizeSq_pos hn'
  rintro _ ⟨t,rfl⟩
  exact turning hf hz (compass_ne _)

theorem realize (hs : sense σ) (hz : X.eval m = 0) :
    ∃ C, oriented X m σ C ∧ rad C m = R := by
  have hc := h.oriented_orbit hf hs hz
  refine ⟨_,hc,funext fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv,rad_zero,h.origin]
  exact rad_unique hc.1 (hf _ hv).1 (h.ray_mem hv)

end DH5.Profile
end
