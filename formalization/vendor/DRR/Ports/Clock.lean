module
/- Adapted from Haibo Lu, I41.Lower.Clock. See REUSE.md. -/

public import DRR.Ports.Scalar
public import I41.Common.PeriodicGlue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Returning from a scalar graph to physical time. The clock is constructed
from its positive continuous speed and is differentiable at both endpoints. -/
noncomputable section
open Set Filter Topology Real Function MeasureTheory
namespace DRR
open Scalar I41

lemma clock_exists {τ : ℝ → ℝ} (hc : ContinuousOn τ T) (hp : ∀ t ∈ T, 0 < τ t) :
    ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ ∀ t ∈ T, HasDerivAt φ (τ t) t := by
  let g := fun x => τ (clampIcc 0 1 zero_le_one x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hc).comp (continuous_clampIcc 0 1 zero_le_one)
  have he : EqOn g τ T := fun t ht => congrArg τ (clampIcc_of_mem zero_le_one ht)
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero_T⟩ hc
  have hm₀ := hp a ha
  have hb : ∀ t, τ a ≤ g t := fun t => hm (clampIcc 0 1 zero_le_one t).2
  let f := fun t => ∫ u in (0:ℝ)..t, g u
  have hf : ∀ t, HasDerivAt f (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h0 : f 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x =>
    by rw [(hf x).deriv]; exact hm₀.trans_le (hb x)
  have hlin : Monotone (fun t => f t - τ a * t) := by
    have hd (t : ℝ) := (hf t).sub ((hasDerivAt_id' t).const_mul (τ a))
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    simpa only [(hd x).deriv,mul_one,sub_nonneg] using hb x
  have hsurj : Surjective f := by
    intro t
    let a₁ := min 0 (t/τ a)
    let a₂ := max 0 (t/τ a)
    have hl : f a₁ ≤ t := by
      have h := hlin (min_le_left 0 (t/τ a))
      have h' := (le_div_iff₀ hm₀).mp (min_le_right 0 (t/τ a))
      unfold a₁
      simp only [h0] at h
      linarith
    have hr : t ≤ f a₂ := by
      have h := hlin (le_max_left 0 (t/τ a))
      have h' := (div_le_iff₀ hm₀).mp (le_max_right 0 (t/τ a))
      unfold a₂
      simp only [h0] at h
      linarith
    have hct : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    exact intermediate_value_univ _ _ hct (show t ∈ Icc _ _ from ⟨hl,hr⟩)
  refine ⟨hmono.orderIsoOfSurjective f hsurj,h0,fun t ht => ?_⟩
  exact (hf t).congr_deriv (he ht)

end DRR
