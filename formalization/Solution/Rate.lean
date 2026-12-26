module

public import Solution.Middle

/-! ### The reciprocal derivative under composition and inversion -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {f g : ℝ → ℝ} {x : ℝ}

theorem changeRate_eq (f : ℝ → ℝ) (x : ℝ) : changeRate f x = -bend f x*step f x := by
  rw [changeRate,bend,step,div_eq_mul_inv]; ring

theorem step_comp (hg : C2 g (f x)) (hf : C2 f x) :
    step (g ∘ f) x = step f x*step g (f x) := by
  rw [step,d_comp hg hf,step,step,mul_inv_rev]

theorem rate_comp (hg : C2 g (f x)) (hf : C2 f x)
    (hn : deriv g (f x) ≠ 0) (hm : deriv f x ≠ 0) :
    changeRate (g ∘ f) x = (changeRate f x-bend g (f x))*step g (f x) := by
  rw [changeRate_eq,step_comp hg hf,bend_comp hg hf hn hm,changeRate_eq,step,step]
  field_simp; ring

theorem step_ne (h : step f x ≠ 0) : deriv f x ≠ 0 := by simpa [step] using h

theorem smooth_step {f : ℝ → ℝ} {x : ℝ} (hf : C2 f x) (h : deriv f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, step f y ≠ 0 :=
  (hf.dd.continuousAt.eventually_ne h).mono fun _ hy => inv_ne_zero hy

theorem exp_ratio {ι : Type*} {l : Filter ι} {g f : ι → ℝ} {K : ℝ} (hg : Tendsto g l (𝓝 0))
    (hf : ∀ᶠ i in l, 0 < f i ∧ |Real.log (f i)| ≤ K*g i^2) :
    Tendsto (fun i => (f i-1)/g i) l (𝓝 0) := by
  have hh := (hg.pow 2).const_mul K
  have ht := hg.abs.const_mul (2*K)
  rw [zero_pow (by decide),mul_zero] at hh
  rw [abs_zero,mul_zero] at ht
  apply abs_bound_zero ht
  filter_upwards [hf,hh.eventually_lt_const one_pos] with i hi hj
  have hk := Real.abs_exp_sub_one_le (hi.2.trans hj.le)
  rw [Real.exp_log hi.1] at hk
  by_cases h : g i = 0
  · simp [h]
  rw [abs_div,div_le_iff₀ (abs_pos.mpr h),mul_assoc,← sq,sq_abs]
  linarith only [hk,hi.2]

theorem ratio_small {ι : Type*} {l : Filter ι} {g f : ι → ℝ} {K : ℝ}
    (hg : Tendsto g l (𝓝 0)) (hf : ∀ᶠ i in l, |f i| ≤ K*g i^2) :
    Tendsto (fun i => f i/g i) l (𝓝 0) := by
  have ht := hg.abs.const_mul K
  rw [abs_zero,mul_zero] at ht
  apply abs_bound_zero ht
  filter_upwards [hf] with i hi
  by_cases h : g i = 0
  · simp [h]
  rwa [abs_div,div_le_iff₀ (abs_pos.mpr h),mul_assoc,← sq,sq_abs]

end DH5
end
