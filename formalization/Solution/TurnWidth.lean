module

public import Solution.TurnBounds

/-! ### A lower bound on the angular speed at the outgoing section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope

variable {p : Params} {C : Orbit} {s : ℝ}

theorem outgoing (h : marked (normalField p) 0 C) (hp : Shallow p) (hc : slack C ≤ 1)
    (hs : s ∈ Icc (μ p) 64) (hg : μ p^2 ≤ G p s) :
    μ p^2/2 ≤ V C s ∧ μ p^3/16 ≤ LogSlope.width p C s := by
  have hv := pos_V h.2 s
  have hw := gap_pos h s
  obtain ⟨hM,hP,_,hm,hG⟩ := hp.data hs
  have hv' : μ p^2/2 ≤ V C s := by
    unfold LogSlope.gap at hw
    linarith only [hg,hw,mul_le_mul_of_nonneg_right hM hv.le]
  refine ⟨hv',?_⟩
  have hμ := hp.scale
  rcases le_total (s/2) (V C s) with ha|ha
  · have hμ' : μ p^3 ≤ μ p := pow_le_of_le_one hμ.le (hp.tiny.trans (by norm_num)) (by decide)
    unfold LogSlope.width LogSlope.gap
    linarith only [hμ',hs.1,hG,ha,le_mul_of_one_le_left hv.le (M_ge p s),hμ]
  have hr : μ p/4 ≤ rise p s (V C s) := by
    unfold rise; linarith only [ha,hP,hs.1,mul_le_of_le_one_left hv.le hm]
  have he : V C s*rise p s (V C s) ≤ 2*LogSlope.width p C s := by
    have hb : Rhs p s (V C s) ≤ 2 := by linarith only [(bound_V h s).2,hc]
    rw [rhs_eq,div_le_iff₀ (show 0 < M p s * V C s - G p s from hw)] at hb
    exact hb
  linarith only [he,mul_le_mul hv' hr (by positivity) hv.le]

theorem central_sign (h : marked (normalField p) 0 C) (hp : Shallow p)
    {N : ℕ} {t : ℝ} (ht : s ∈ Icc (-t) t) (hs : t ≤ 1) (hg : t ≤ N*gp p s) :
    N*stretch p C s + speed p C s ≤ 0 := by
  obtain ⟨hm,he⟩ := hp.m (ht.2.trans (hs.trans (by norm_num)))
  have hv := pos_V h.2 s
  rw [speed_eq h,stretch,← mul_div_assoc,← add_div,div_nonpos_iff]
  refine Or.inr ⟨?_,(gap_pos h s).le⟩
  unfold rise P
  linarith only [hg,ht.2,mul_nonneg hp.delta.le (sq_nonneg s),mul_pos hm hv,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N)
      (mul_nonpos_of_nonpos_of_nonneg he hv.le)]

theorem outside (h : marked (normalField p) 0 C) (hp : Shallow p)
    (hs : s ∈ Icc (μ p) 64) : gain p C s 64 ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hj := (LogSlope.jac_cont h).intervalIntegrable s 64 (μ := MeasureTheory.volume)
  have hn (t) (ht : t ∈ Icc s 64) : LogSlope.jac p C t ≤ 0 := by
    rw [LogSlope.jac_eq h]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp.positive
        ⟨hs.1.trans ht.1,ht.2⟩).le) (pos_V h.2 _).le) (sq_nonneg _)
  simpa using! intervalIntegral.integral_mono_on (g := fun _ => 0) hs.2 hj
    intervalIntegrable_const hn

theorem width_small {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => LogSlope.width (p i) (C i) (x i)) atTop (𝓝 0) := by
  obtain ⟨h₀,h₂,hd⟩ := h.limit (Or.inl rfl)
  have hg := ((h₀.add (h.coeff.mul hx)).add (h₂.mul (hx.pow 2))).add (hd.mul (hx.pow 3))
  have hm := ((h.norm.2.1.pow 2).mul (hx.pow 2)).const_add 1
  simpa [LogSlope.width,LogSlope.gap,G,M] using! (hm.mul (negative_limit h hx le_rfl)).sub hg

end DH5.Infinity
end
