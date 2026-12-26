module

public import Solution.ReverseFocus

/-! ### Bounding the multiplicity of a sink by that of the reversed source -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m p n : Point} {C : Orbit}

theorem reverse_order (hc : IsPeriodicOrbit X C)
    (hm : limitCycleMultiplicity (reverseField X) C ≤ 2) :
    limitCycleMultiplicity X C ≤ limitCycleMultiplicity (reverseField X) C := by
  have hy := periodic_reverse hc
  by_cases he : floquetMultiplier X C = 1
  · have ⟨u,_,_,_,_,hg,_⟩ := hc
    have hp : u 0 ∈ C := hg.symm ▸ mem_range_self _
    obtain ⟨n,T,f,τ,r,hf⟩ := exists_isFirstReturnMap_of_periodicOrbit hy hp
    have hr : Return (reverseField X) C (u 0) n f := ⟨T,τ,r,hf⟩
    have hn : det2 (X.eval (u 0)) n ≠ 0 := by
      have h := hf.2.2.1
      rw [reverse_eval,show det2 (-X.eval (u 0)) n = -det2 (X.eval (u 0)) n by
        dsimp [det2]; ring] at h
      exact neg_ne_zero.mp h
    obtain ⟨γ,S,h₀,hγ⟩ := exists_isMinimalPeriodParam hc _ hp
    obtain ⟨F,s,a,hF⟩ := exists_isFirstReturnMap h₀ hγ hn
    have hq : Return X C (u 0) n F := ⟨S,s,a,hF⟩
    obtain ⟨g,hi⟩ := hr.smooth.inverse (hr.first.trans_ne (floquetMultiplier_pos hy).ne')
    have hv : Route X (line (u 0) n) (line (u 0) n) 0 g := by
      have hh : Route (reverseField (reverseField X)) _ _ (f 0) g := hr.route.inverse hi
      rwa [reverse_reverse,hr.fixed] at hh
    obtain ⟨k,_,hd,hdd⟩ := hq.jets hv (by simpa only [hr.fixed] using hi.inv)
    rw [he,one_pow] at hd
    have ht : floquetMultiplier (reverseField X) C = 1 := by
      have ht := hi.first
      rwa [hr.fixed,hd,hr.first,eq_comm,inv_eq_one] at ht
    obtain ⟨hd',hm'⟩ := hr.order_two ht hm
    have hu : dd F 0 ≠ 0 := by
      intro hf'
      apply hd'
      have hh := hi.second
      rw [hr.fixed,bend,bend,hd,hr.first,ht,hdd he,hf',mul_zero] at hh
      simpa using hh.symm
    exact le_of_eq ((hq.mult.trans (mult_two hq.fixed (hq.deriv_zero he)
      (by rwa [dd_disp hq.smooth]))).trans hm'.symm)
  rw [(simple_of_ne hc he).2.1]
  exact one_le_limitCycleMultiplicity hy

theorem enclosed_reversed (h : enclosed (reverseField X) m ≤ 2) : enclosed X m ≤ 2 := by
  classical
  refine iSup₂_le fun s hs => le_trans ?_ h
  have hm : ∀ C ∈ s, IsLimitCycle (reverseField X) C ∧ inside C m :=
    fun C hc => ⟨limit_reverse (hs C hc).1,(hs C hc).2⟩
  have hu : ∑ C ∈ s, limitCycleMultiplicity (reverseField X) C ≤ enclosed (reverseField X) m :=
    le_iSup₂_of_le s hm le_rfl
  exact (Finset.sum_le_sum fun C hc => reverse_order (hs C hc).1.1
    ((Finset.single_le_sum (f := limitCycleMultiplicity (reverseField X))
      (fun _ _ => bot_le) hc).trans (hu.trans h))).trans hu

end DH5
end
