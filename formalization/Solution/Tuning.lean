module

public import Solution.TranslationRange

/-! ### Exact translation by intermediate values and convergence of the chosen third root -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup.Range

open Law
variable {k B η ε c : ℝ} {S : Setup k} (h : S.Range B η)
include h

theorem tune : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ c ∈ Icc (1-η) (1+η),
    S.firstGap c ε = -(2*S.bias ε) := by
  have hp := h.positive
  have hl : 0 < S.target (1-η) := by
    rw [target_eq,sub_sub_cancel]
    exact mul_pos (mul_pos S.multiplier_pos hp) (Real.exp_pos _)
  have hr : 0 < -S.target (1+η) := by
    rw [target_eq]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg S.multiplier_pos (by linarith)) (Real.exp_pos _))
  have ht := S.error_zero.add (S.bias_zero.const_mul 2)
  rw [mul_zero,add_zero] at ht
  filter_upwards [h.valid,ht.eventually_lt_const (lt_min hl hr)] with e hf he
  have hh : 1-η ≤ 1+η := by linarith
  have hc : ContinuousOn (fun c => S.firstGap c e) (Icc (1-η) (1+η)) :=
    fun _ hi => ((h.window hf (h.within hi).1).continuous hf.1.toSpaced).continuousWithinAt
  apply intermediate_value_Icc' hh hc
  have h₁ := (abs_le.mp (h.estimate hf (left_mem_Icc.mpr hh))).1
  have h₂ := (abs_le.mp (h.estimate hf (right_mem_Icc.mpr hh))).2
  constructor <;> linarith only [h₁,h₂,(lt_min_iff.mp he).1,(lt_min_iff.mp he).2,S.bias_pos e]

theorem target_bound (hc : c ∈ Icc (1-η) (1+η)) :
    S.multiplier*|c-1| ≤ |S.target c| := by
  have hp := S.basic.middle.trans (h.within hc).2
  have hp' : 0 < c := lt_trans (by norm_num [a]) hp
  rw [S.target_eq,abs_mul,abs_mul,abs_of_pos S.multiplier_pos,abs_sub_comm c 1,
    abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_right (mul_nonneg S.multiplier_pos.le (abs_nonneg _))
    (Real.one_le_exp_iff.mpr hp'.le)

theorem selection : ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 1) ∧
    Band k (fun ε => exampleField a S.L.b S.L.τ (c ε) ε) := by
  obtain ⟨c,hc⟩ := select_tail h.tune
  have hm := S.multiplier_pos
  refine ⟨c,?_,?_⟩
  · have ht := (S.error_zero.add (S.bias_zero.const_mul 2)).div_const S.multiplier
    rw [mul_zero,add_zero,zero_div] at ht
    have hu : Tendsto (fun e => c e-1) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply abs_bound_zero ht
      filter_upwards [h.valid,hc] with e hf he
      have hv := h.estimate hf he.1
      rw [he.2] at hv
      have hw := h.target_bound he.1
      rw [le_div_iff₀ hm,mul_comm]
      apply hw.trans
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,S.bias_pos e]
    simpa using hu.add_const 1
  filter_upwards [h.valid,hc,S.angles_all h.positive] with e hf he ht β hb
  obtain ⟨hm',hd,hb'⟩ := ht β hb (c e)
  have hs := (h.within he.1).1
  have hh := (h.window hf hs).paired hf.1 he.2 hm' (hf.2 _ _ hs hd) hb'
  exact hh

end DH5.Three.Setup.Range
end
