module
public import DRR.Ports.Clock

/-! A linkage test only. No statement about DH5 occurs here. -/
@[expose] public section
open I41

/-- Two independent interfaces in the registered planar libraries. -/
theorem DH5Smoke.interfaces :
    (∀ (X : QuadField) (C : Set (ℝ × ℝ)) (p n : ℝ × ℝ) (T : ℝ)
      (P τ : ℝ → ℝ) (r : ℝ), IsFirstReturnMap X C p n T P τ r →
        limitCycleMultiplicity X C = returnMultiplicity P) ∧
    (∀ (u : ℝ → ℝ), ContinuousOn u (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < u t) →
      ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (u t) t) :=
  ⟨fun _ _ _ _ _ _ _ _ h => limitCycleMultiplicity_eq_returnMultiplicity h,
   fun _ hc hp => DRR.clock_exists hc hp⟩
