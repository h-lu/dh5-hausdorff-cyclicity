module

public import Solution.CycleMass

/-! ### Reversal of time at a focus and comparison of return orders -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def reverseField (X : QuadField) := (-1:ℝ) • X

theorem reverse_eval (X : QuadField) (p : Point) : (reverseField X).eval p = -X.eval p := by
  rw [reverseField,QuadField.eval_smul,neg_one_smul]

theorem reverse_reverse (X : QuadField) : reverseField (reverseField X) = X := by
  simp [reverseField]

variable {X : QuadField} {m p n : Point} {C : Orbit} {l ε : ℝ}

theorem spectrum.reverse (h : spectrum X m l ε) : spectrum (reverseField X) m (-l) ε := by
  obtain ⟨hz,hl,hε,ht,hj⟩ := h
  have he : fderiv ℝ (reverseField X).eval m = -fderiv ℝ X.eval m := by
    rw [show (reverseField X).eval = -X.eval from funext (reverse_eval X),fderiv_neg]
  refine ⟨by rw [reverse_eval,hz,neg_zero],neg_ne_zero.mpr hl,hε,?_,?_⟩
  · unfold tr at *
    simp only [he,neg_apply,Prod.fst_neg,Prod.snd_neg]
    linarith only [ht]
  unfold jac det2 at *
  simp only [he,neg_apply,Prod.fst_neg,Prod.snd_neg]
  linarith only [hj]

theorem periodic_reverse (h : IsPeriodicOrbit X C) : IsPeriodicOrbit (reverseField X) C := by
  obtain ⟨γ,T,hT,hγ,hp,rfl,t,ht⟩ := h
  refine ⟨fun s => γ (-s),T,hT,fun s => ?_,fun s => ?_,?_, -t,by simpa⟩
  · rw [reverse_eval]
    simpa using! (hγ (-s)).scomp s (hasDerivAt_id' s).neg
  · simpa using (hp (-(s+T))).symm
  ext y; exact ⟨by rintro ⟨s,rfl⟩; exact ⟨-s,by simp⟩,by rintro ⟨s,rfl⟩; exact ⟨-s,rfl⟩⟩

theorem limit_reverse (h : IsLimitCycle X C) : IsLimitCycle (reverseField X) C := by
  obtain ⟨hc,W,hw,hh⟩ := h
  exact ⟨periodic_reverse hc,W,hw,fun D hd => hh D (by simpa only [reverse_reverse] using periodic_reverse hd)⟩

theorem Return.order_two {f : ℝ → ℝ} (h : Return X C p n f)
    (ht : floquetMultiplier X C = 1) (hm : limitCycleMultiplicity X C ≤ 2) :
    dd f 0 ≠ 0 ∧ limitCycleMultiplicity X C = 2 := by
  rw [h.mult] at hm
  have hd : dd f 0 ≠ 0 := by
    intro he
    have hh : (↑(3:ℕ) : ℕ∞) ≤ returnMultiplicity f := by
      refine le_sInf ?_
      rintro _ ⟨k,rfl,hk⟩
      rw [ENat.natCast_le_natCast]
      by_contra! hn
      change iteratedDeriv k (disp f) 0 ≠ 0 at hk
      interval_cases k
      · simp [disp,h.fixed] at hk
      · exact hk (by rw [iteratedDeriv_one,h.deriv_zero ht])
      exact hk (by rw [dd_disp h.smooth,he])
    exact (by norm_num : (2:ℕ∞) < ↑(3:ℕ)).not_ge (hh.trans hm)
  exact ⟨hd,h.mult.trans (mult_two h.fixed (h.deriv_zero ht) (by rwa [dd_disp h.smooth]))⟩

end DH5
end
