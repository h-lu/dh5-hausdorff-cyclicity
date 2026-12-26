module

public import Solution.Selection

/-! ### Strict sign of the cubic across the regular turn -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope

structure Bad (p : ℕ → Params) (C : ℕ → Orbit) : Prop extends Sequence p C 0 where
  multiplier : ∀ i, 1 ≤ floquetMultiplier (normalField (p i)) (C i)

structure Strip (p : Params) (C : Orbit) (K : ℝ) : Prop where
  orbit : marked (normalField p) 0 C
  field : Shallow p
  large : 128 ≤ K
  small : K*μ p ≤ 1
  sign : ∀ s ∈ Icc (-(K*μ p)) (K*μ p), G p s ≤ -μ p^2/2

variable {p : ℕ → Params} {C : ℕ → Orbit} {K : ℝ}

theorem Bad.scale (h : Bad p C) :
    Tendsto (fun i => (p i).a₁/μ (p i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, (p i).a₀ = -μ (p i)^2 :=
  regular_scale h.toSequence h.multiplier

theorem Bad.strip (h : Bad p C) (hk : 128 ≤ K) :
    ∀ᶠ i in atTop, Strip (p i) (C i) K := by
  have hp := mu_limit h.toSequence
  have ht := hp.const_mul K
  rw [mul_zero] at ht
  obtain ⟨_,h₂,hδ⟩ := h.limit (Or.inl rfl)
  have hs : ∀ᶠ i in atTop, ∀ t ∈ Icc (-K) K,
      (p i).a₁/μ (p i)*t + (p i).a₂*t^2 + (p i).δ*μ (p i)*t^3 ≤ 1/2 := by
    apply eventually_compact isCompact_Icc
    intro t _
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 t
    have hf : Tendsto Prod.fst l atTop := tendsto_fst
    have hg : Tendsto Prod.snd l (𝓝 t) := tendsto_snd
    have he := (((h.scale.1.comp hf).mul hg).add ((h₂.comp hf).mul (hg.pow 2))).add
      (((hδ.mul hp).comp hf).mul (hg.pow 3))
    simp only [zero_mul,add_zero] at he
    exact (he.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono fun _ hi => hi.le
  filter_upwards [shallow h.toSequence,ht.eventually_lt_const one_pos,h.scale.2,hs]
    with i hi hj ha hb
  refine ⟨h.orbit i,hi,hk,hj.le,?_⟩
  intro s hu
  have hm := hi.scale
  have he := hb (s/μ (p i)) ⟨(le_div_iff₀ hm).mpr (by rw [neg_mul]; exact hu.1),
    (div_le_iff₀ hm).mpr hu.2⟩
  rw [G,ha]
  have hv := mul_le_mul_of_nonneg_right he (sq_nonneg (μ (p i)))
  field_simp at hv
  linarith only [hv]

variable {p : Params} {C : Orbit}
namespace Strip
variable (h : Strip p C K)
include h

theorem pos : 0 < K := by linarith only [h.large]

theorem radius : 0 < K*μ p := mul_pos h.pos h.field.scale

theorem speed_bound {s : ℝ} (hs : s ∈ Icc (-(K*μ p)) (K*μ p)) :
    speed p C s ≤ 2*K/μ p := by
  have hm := h.field.scale
  have hv := pos_V h.orbit.2 s
  have h₁ : rise p s (V C s) ≤ K*μ p := by
    unfold rise P
    linarith only [hs.2,mul_nonneg h.field.delta.le (sq_nonneg s),
      mul_pos (h.field.m (hs.2.trans (h.small.trans (by norm_num)))).1 hv]
  have h₂ : μ p^2/2 ≤ LogSlope.width p C s := by
    unfold LogSlope.width LogSlope.gap
    linarith only [h.sign _ hs,mul_pos (M_pos p s) hv]
  rw [speed_eq h.orbit,div_le_iff₀ (show 0 < LogSlope.width p C s from gap_pos h.orbit _)]
  apply h₁.trans
  calc
    _ = 2*K/μ p * (μ p^2/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by have := h.pos; positivity)

end Strip

end DH5.Infinity
end
