module

public import Solution.SpinSection

/-! ### Local order and isolation of the radial fixed point -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {C : Orbit} {m p n : Point} {f g : ℝ → ℝ}

theorem Return.unique (hf : Return X C p n f) (hg : Return X C p n g) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨T,_,_,h⟩ := hf
  obtain ⟨S,_,_,k⟩ := hg
  obtain ⟨u,hu,hu'⟩ := h.2.1
  obtain ⟨v,hv,hv'⟩ := k.2.1
  have he := funext (quadField_ode_unique_univ hu'.2.1 hv'.2.1 (hu.trans hv.symm))
  subst v
  have he' := le_antisymm (hu'.2.2.2.2.2 S hv'.1 hv'.2.2.1)
    (hv'.2.2.2.2.2 T hu'.1 hu'.2.2.1)
  subst S
  exact (isFirstReturnMap_unique_near_zero h k).1

theorem Return.mult (hf : Return X C p n f) : limitCycleMultiplicity X C = returnMultiplicity f :=
  limitCycleMultiplicity_eq_returnMultiplicity hf.choose_spec.choose_spec.choose_spec

theorem limit_of_finite (hc : IsPeriodicOrbit X C) (h : limitCycleMultiplicity X C < ⊤) :
    IsLimitCycle X C := by
  have ⟨u,_,_,_,_,he,_⟩ := hc
  obtain ⟨n,_,_,_,_,hf⟩ := exists_isFirstReturnMap_of_periodicOrbit hc
    (p₀ := u 0) (he.symm ▸ mem_range_self _)
  rw [limitCycleMultiplicity_eq_returnMultiplicity hf] at h
  exact isLimitCycle_of_returnMultiplicity_lt_top hf h

theorem simple_of_ne (hc : IsPeriodicOrbit X C) (h : floquetMultiplier X C ≠ 1) : simple X C := by
  have he := (isHyperbolic_iff_limitCycleMultiplicity_eq_one hc).mp h
  exact ⟨limit_of_finite hc (by rw [he]; simp),he,h⟩

theorem mult_two (hz : f 0 = 0) (h₁ : deriv (disp f) 0 = 0)
    (h₂ : iteratedDeriv 2 (disp f) 0 ≠ 0) : returnMultiplicity f = 2 := by
  apply le_antisymm
  · refine sInf_le ⟨2,by norm_num,h₂⟩
  refine le_sInf ?_
  rintro _ ⟨n,rfl,h⟩
  change (↑(2:ℕ) : ℕ∞) ≤ ↑n
  rw [ENat.natCast_le_natCast]
  by_contra! hn
  change iteratedDeriv n (disp f) 0 ≠ 0 at h
  interval_cases n
  · simp [disp,hz] at h
  · exact h (by rw [iteratedDeriv_one,h₁])

theorem Return.deriv_zero (hf : Return X C p n f) (he : floquetMultiplier X C = 1) :
    deriv (disp f) 0 = 0 := by rw [d_disp hf.smooth,hf.first,he,sub_self]

theorem Bent.pos (hb : Bent X m C) (hf : Return X C p (p-m) f) :
    0 < iteratedDeriv 2 (disp f) 0 := by
  obtain ⟨T,g,τ,r,hg,h⟩ := hb p hf.choose_spec.choose_spec.choose_spec.1
  have hk := hf.unique (show Return X C p (p-m) g from ⟨T,τ,r,hg⟩)
  have hh : disp f =ᶠ[𝓝 0] disp g := hk.mono fun _ he => by rw [disp,disp,he]
  rwa [hh.iteratedDeriv_eq 2]

theorem Bent.double (hb : Bent X m C) (hc : marked X m C) (he : floquetMultiplier X C = 1) :
    doubleCycle X C := by
  obtain ⟨T,f,τ,r,hf,h⟩ := hb _ hc.south_point
  have hh : Return X C _ _ f := ⟨T,τ,r,hf⟩
  have hm := hh.mult.trans (mult_two hh.fixed (hh.deriv_zero he) h.ne')
  exact ⟨limit_of_finite hc.1 (by rw [hm]; exact ENat.natCast_lt_top 2),hm⟩

end DH5
end
