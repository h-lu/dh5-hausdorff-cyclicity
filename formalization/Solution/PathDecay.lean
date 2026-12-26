module

public import Solution.PathAnalytic

/-! ### Exponential decay in the spectral ratio implies flatness in the germ parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {t ε g : ℕ → ℝ} {f : ℝ → ℝ} {K : ℝ}

theorem slow (ht : Tendsto t atTop (𝓝[≠] 0)) (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (he : ∀ n, f (t n) = ε n^2) (hp : ∀ n, 0 < ε n) :
    Tendsto (fun i => ε i*Real.log |t i|) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun i => |t i|) atTop (𝓝[>] 0) := by
    obtain ⟨ha,hb⟩ := tendsto_nhdsWithin_iff.mp ht
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.abs,hb.mono fun _ h => abs_pos.mpr h⟩
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp hf.differentiableAt.hasDerivAt).comp ht
  have h₂ := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1/2 by norm_num)).comp h₀
  have h₃ := h₂.mul h₁.abs.sqrt
  rw [zero_mul] at h₃
  apply h₃.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with n hn
  change t n ≠ 0 at hn
  dsimp only [Function.comp_apply]
  rw [← Real.sqrt_eq_rpow,slope_def_field,hz,he,sub_zero,sub_zero,abs_div,
    abs_of_nonneg (sq_nonneg (ε n)),Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (hp n).le]
  have := Real.sqrt_pos.mpr (abs_pos.mpr hn)
  field_simp

theorem powers (ht : Tendsto t atTop (𝓝[≠] 0))
    (he : Tendsto ε atTop (𝓝[>] 0)) (hs : Tendsto (fun i => ε i*Real.log |t i|) atTop (𝓝 0))
    (hK : 0 < K) (hg : ∀ᶠ i in atTop, |g i| ≤ K*Real.exp (-Real.pi/ε i)) :
    ∀ n : ℕ, Tiny (seq t^n) (seq g) := by
  intro n
  let d := fun i => |t i|^n
  have hp : ∀ᶠ i in atTop, 0 < d i :=
    (tendsto_nhdsWithin_iff.mp ht).2.mono fun _ hi => pow_pos (abs_pos.mpr hi) _
  have hh : Tendsto (fun i => ε i*Real.log (d i)) atTop (𝓝 0) := by
    have ha := hs.const_mul (n:ℝ)
    rw [mul_zero] at ha
    exact ha.congr fun i => by unfold d; rw [Real.log_pow]; ring
  have hu := tiny_exp he hp hK (half_pos Real.pi_pos)
    ((hh.eventually_const_lt (by linarith only [Real.pi_pos] :
      -Real.pi+Real.pi/2 < 0)).mono fun _ hi => hi.le) hg
  have hd : seq d = |seq t^n| := by rw [abs_pow]; rfl
  rw [hd] at hu
  exact Lim.squeeze hu (by rw [abs_div,abs_div,abs_abs])

end DH5.Pathway
end
