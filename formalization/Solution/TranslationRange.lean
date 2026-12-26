module

public import Solution.Translation

/-! ### A fixed parameter interval and an analytic path to its left of the central value -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law

variable {k B η ε c : ℝ} (S : Setup k)

def family (B η ε : ℝ) : Prop :=
  S.Precise B ε ∧ ∀ c d, |c-1| ≤ η → |d| ≤ η → S.Window B ε c d

structure Range (B η : ℝ) : Prop where
  positive : 0 < η
  above : S.L.b < 1-η
  valid : ∀ᶠ ε in 𝓝[>] (0:ℝ), S.family B η ε

theorem range : ∃ B η, S.Range B η := by
  obtain ⟨B,_,η,hη,hf⟩ := S.rectangle
  have hb := S.margin.params.2.2.1
  let r := min η ((1-S.L.b)/2)
  have hr : 0 < r := lt_min hη (by linarith)
  have hs : r ≤ η := min_le_left ..
  refine ⟨B,r,hr,by linarith only [hb,show r ≤ (1-S.L.b)/2 from min_le_right _ _],?_⟩
  filter_upwards [S.precise B,hf] with e hp he
  exact ⟨hp,fun c d hc hd => he c d (hc.trans hs) (hd.trans hs)⟩

variable {S}
namespace Range
variable (h : S.Range B η)
include h

theorem window (hf : S.family B η ε) (hc : |c-1| ≤ η) : S.Window B ε c 0 :=
  hf.2 _ _ hc (by rw [abs_zero]; exact h.positive.le)

theorem within (hc : c ∈ Icc (1-η) (1+η)) : |c-1| ≤ η ∧ S.L.b < c := by
  exact ⟨abs_le.mpr (by constructor <;> linarith only [hc.1,hc.2]),h.above.trans_le hc.1⟩

theorem estimate (hf : S.family B η ε) (hc : c ∈ Icc (1-η) (1+η)) :
    |S.firstGap c ε-S.target c| ≤ S.error ε :=
  (h.window hf (h.within hc).1).first_estimate hf.1.toSpaced

theorem single :
    ∃ c₁, S.L.b < c₁ ∧ c₁ < 1 ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ C, marked (exampleField a S.L.b S.L.τ c₁ ε) m₀ C := by
  have hp := S.reserve_pos B
  have hh := (S.target_cont.tendsto 1).eventually_lt_const
    (show S.target 1 < S.reserve B/8 by rw [target_eq]; norm_num; exact hp)
  have hx := h.positive
  obtain ⟨c,hc,hy⟩ := (((eventually_mem_set.mpr (Ioo_mem_nhdsLT (sub_lt_self 1 hx))).and
    (hh.filter_mono nhdsWithin_le_nhds)) : ∀ᶠ c in 𝓝[<] (1:ℝ),
    c ∈ Ioo (1-η) 1 ∧ S.target c < S.reserve B/8).exists
  have hi : c ∈ Icc (1-η) (1+η) := ⟨hc.1.le,by linarith only [hc.2,hx]⟩
  have ht : 0 < S.target c := by
    rw [target_eq]
    exact mul_pos (mul_pos S.multiplier_pos (sub_pos.mpr hc.2)) (Real.exp_pos _)
  refine ⟨c,(h.within hi).2,hc.2,?_⟩
  filter_upwards [h.valid,S.error_zero.eventually_lt_const
    (lt_min ht (show 0 < S.reserve B/8 by positivity))] with e hf he
  have he' := lt_min_iff.mp he
  have hv := abs_le.mp (h.estimate hf hi)
  apply (h.window hf (h.within hi).1).single hf.1
  constructor <;> linarith only [he'.1,he'.2,hv.1,hv.2,hy]

end Range

end DH5.Three.Setup
end
