module

public import Solution.RegularSlope

/-! ### Limits for transfers with uniformly convergent variational coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open intervalIntegral

variable {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {x y c : ℝ} {g h : ι → ℝ → ℝ}

theorem short_integral {f : ℝ → ℝ} {a b K : ℝ} (hf : ∀ t ∈ uIcc a b, |f t| ≤ K) :
    |∫ t in a..b, f t| ≤ K * |b-a| := by
  simpa only [Real.norm_eq_abs] using!
    norm_integral_le_of_norm_le_const (a := a) (b := b) (C := K) (f := f)
      (fun _ ht => by rw [Real.norm_eq_abs]; exact hf _ (uIoc_subset_uIcc ht))

theorem partial_amplitude {g : ℝ → ℝ} {a b K t : ℝ}
    (hg : ∀ s ∈ uIcc a b, |g s| ≤ K) (hk : 0 ≤ K) (ht : t ∈ uIcc a b) :
    amplitude g a t ≤ Real.exp (K*|b-a|) := by
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ((short_integral (f := g)
    (fun _ hs => hg _ (uIcc_subset_uIcc_left ht hs))).trans (mul_le_mul_of_nonneg_left ?_ hk))
  rcases le_total a b with ha|ha
  · rw [uIcc_of_le ha] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith only [ht.2]
  rw [uIcc_of_ge ha] at ht
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr ha)]
  exact neg_le_neg (by gcongr; exact ht.1)

theorem integral_zero_limit (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hg : ∀ η > 0, ∀ᶠ i in l, ∀ s ∈ uIcc (a i) (b i), |g i s| ≤ η) :
    Tendsto (fun i => ∫ t in a i..b i, g i t) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/(|y-x|+1) := by positivity
  filter_upwards [hg _ hp,(hb.sub ha).abs.eventually_lt_const (lt_add_one _)] with i hi hj
  rw [Real.dist_eq,sub_zero]
  apply (short_integral hi).trans_lt
  simpa only [div_mul_cancel₀ _ (by positivity : |y-x|+1 ≠ 0)] using
    mul_lt_mul_of_pos_left hj hp

theorem amplitude_limit (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hc : ∀ᶠ i in l, ContinuousOn (g i) (uIcc (a i) (b i)))
    (hg : ∀ η > 0, ∀ᶠ i in l, ∀ s ∈ uIcc (a i) (b i), |g i s-c| ≤ η) :
    Tendsto (fun i => amplitude (g i) (a i) (b i)) l (𝓝 (Real.exp ((y-x)*c))) := by
  apply Tendsto.rexp
  apply tendsto_sum_zero ((hb.sub ha).mul_const c)
  apply (integral_zero_limit (g := fun i s => g i s-c) ha hb hg).congr'
  filter_upwards [hc] with i hi
  rw [integral_sub hi.intervalIntegrable intervalIntegrable_const,integral_const,smul_eq_mul]

theorem distortion_limit (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hg : ∀ᶠ i in l, ∀ s ∈ uIcc (a i) (b i), |g i s| ≤ 2)
    (hh : ∀ η > 0, ∀ᶠ i in l, ∀ s ∈ uIcc (a i) (b i), |h i s| ≤ η) :
    Tendsto (fun i => distortion (g i) (h i) (a i) (b i)) l (𝓝 0) := by
  apply integral_zero_limit (g := fun i t => h i t*amplitude (g i) (a i) t) ha hb
  intro η he
  filter_upwards [hg,(hb.sub ha).abs.eventually_lt_const (lt_add_one _),
    hh _ (by positivity : 0 < η/Real.exp (2*(|y-x|+1)))] with i hi hj hk
  intro s hs
  rw [abs_mul,abs_of_pos (show 0 < amplitude (g i) (a i) s from Real.exp_pos _)]
  refine (mul_le_mul (hk _ hs) (partial_amplitude hi (by norm_num) hs) (Real.exp_pos _).le
    (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hj.le (by norm_num))) (by positivity)).trans_eq
    (div_mul_cancel₀ _ (Real.exp_pos _).ne')

end DH5.Scalar
end
