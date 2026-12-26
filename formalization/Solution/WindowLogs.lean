module

public import Solution.WindowSample

/-! ### Exponential estimates at the width of a counterexample -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {ε d g m : ℕ → ℝ} {K ξ : ℝ}

theorem log_small {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (h : Tendsto u l (𝓝[>] 0)) : Tendsto (fun i => u i*Real.log (u i)) l (𝓝 0) := by
  simpa only [Function.comp_def,Real.rpow_one,mul_comm] using
    (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 from one_pos)).comp h

theorem tiny_exp (he : Tendsto ε atTop (𝓝[>] 0)) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hk : 0 < K) (hξ : 0 < ξ)
    (hw : ∀ᶠ i in atTop, -Real.pi+ξ ≤ ε i * Real.log (d i))
    (h : ∀ᶠ i in atTop, |g i| ≤ K * Real.exp (-Real.pi/ε i)) :
    Tiny (seq d) (seq g) := by
  have ht := Real.tendsto_exp_atBot.comp
    (he.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hξ))
  have ht' := ht.const_mul K
  rw [mul_zero] at ht'
  refine seq_lim (f := fun i => g i/d i) (abs_bound_zero ht' ?_)
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2,hd,hw,h] with i hi hj hw' hg
  change 0 < ε i at hi
  change |g i/d i| ≤ K*Real.exp (-ξ*(ε i)⁻¹)
  rw [abs_div,abs_of_pos hj]
  apply (div_le_div_of_nonneg_right hg hj.le).trans
  rw [mul_div_assoc,← Real.exp_log hj,← Real.exp_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  rw [Real.exp_le_exp,← div_eq_mul_inv,sub_le_iff_le_add,div_le_iff₀ hi,add_mul,
    div_mul_cancel₀ _ hi.ne']
  linarith only [hw']

theorem tiny_relative (he : Tendsto ε atTop (𝓝[>] 0)) (hd : ∀ᶠ i in atTop, 0 < d i)
    (hm : ∀ᶠ i in atTop, 0 < m i) (hg : ∀ᶠ i in atTop, g i ≠ 0)
    (hw : ∀ᶠ i in atTop, -Real.pi+ξ ≤ ε i * Real.log (d i))
    (h : Tendsto (fun i => ε i * Real.log (|g i|/m i)) atTop atBot) :
    Tiny (Cub.measured (seq d) ((seq ε^2)^2*seq m)) (seq g) := by
  let D := fun i => d i*(d i*(d i*((ε i^2)^2*m i)))
  have hp := (tendsto_nhdsWithin_iff.mp he).2
  have hf := h.atBot_add (((log_small he).const_mul (-4)).add_const (3*(Real.pi-ξ)))
  have ht : Tendsto (fun i => Real.log |g i/D i|) atTop atBot := by
    apply tendsto_atBot_mono' _ _ (hf.atBot_mul_atTop₀ he.inv_tendsto_nhdsGT_zero)
    filter_upwards [hd,hp,hm,hg,hw] with i hi hj hk hl hu
    change 0 < ε i at hj
    have hz : 0 < D i := by unfold D; positivity
    change Real.log |g i/D i| ≤
      (ε i*Real.log (|g i|/m i)+(-4*(ε i*Real.log (ε i))+3*(Real.pi-ξ)))*(ε i)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ hj,abs_div,abs_of_pos hz,
      Real.log_div (abs_ne_zero.mpr hl) hz.ne',Real.log_div (abs_ne_zero.mpr hl) hk.ne']
    unfold D
    rw [Real.log_mul hi.ne' (by positivity),Real.log_mul hi.ne' (by positivity),
      Real.log_mul hi.ne' (by positivity),Real.log_mul (by positivity) hk.ne',
      Real.log_pow,Real.log_pow]
    push_cast
    linarith only [hu]
  apply seq_lim (f := fun i => g i/D i)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply (Real.tendsto_exp_atBot.comp ht).congr'
  filter_upwards [hd,hp,hm,hg] with i hi hj hk hl
  change 0 < ε i at hj
  exact Real.exp_log (abs_pos.mpr (div_ne_zero hl (by unfold D; positivity)))

end DH5.Window
end
