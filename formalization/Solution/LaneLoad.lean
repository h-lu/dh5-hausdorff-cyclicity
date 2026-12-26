module

public import Solution.LaneJetEnd

/-! ### Obtaining the quantitative hypotheses from long flights -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

theorem ew_small {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    {a : ℝ} (ha : a < 0) : Tendsto (fun i => Ew a (t i)) l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg ha)

theorem rem_le {ω : ℝ} (hw : 0 < ω) : ∀ᶠ T in atTop, rem ω T ≤ Ew (-0.01) T := by
  have ht : Tendsto (fun t : ℝ => 0.14*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<0.14)
  filter_upwards [ht.eventually (Core.power_exp (1000000+20/ω) 1),eventually_ge_atTop 1]
    with t he hh
  rw [rem,Ew,Ew,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  rw [show -0.01*t- -0.15*t = 0.14*t by ring]
  rw [pow_one] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,hh,le_mul_of_one_le_right (by positivity : 0 ≤ ω⁻¹) hh,inv_pos.mpr hw]

theorem exp_gap {r x : ℝ} (hp : 0 < r) (hx : 0 < x)
    (h : |x-r| ≤ r/2) : |Real.log x-Real.log r| ≤ 2*|x-r|/r := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hp)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hx.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at h₁
  rw [Real.log_div hp.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at h₂
  rw [abs_le,← neg_le_neg_iff,neg_neg,neg_sub,le_div_iff₀ hp,le_div_iff₀ hp]
  constructor
  · rcases le_total (Real.log r-Real.log x) 0 with hh|hh
    · exact (mul_nonpos_of_nonpos_of_nonneg hh hp.le).trans (by positivity)
    linarith only [h₂,mul_le_mul_of_nonneg_left
      (by linarith only [(abs_le.mp h).1] : r ≤ 2*x) hh,neg_le_abs (x-r)]
  linarith only [h₁,le_abs_self (x-r),abs_nonneg (x-r)]

variable {q : Data} {u T t ω : ℝ} {r w : ℝ → ℝ}

theorem Narrow.shadow (e : Narrow q u T r w ω)
    (hs : Ew (-0.01) T ≤ V q (r T) (w T))
    (ht : 100*Ew (-0.78) T ≤ 1) :
    ∃ y, Shadow q u T r w ω y := by
  obtain ⟨y,hy⟩ := e.project
  have hz := e.toFlight.strip _ (right_mem_Icc.mpr e.duration.le)
  have hw : |V q (r T) (w T)-P q (y T)| ≤ 27*Ew (-0.8) T := by
    have ha := (e.height (right_mem_Icc.mpr e.duration.le)).weaken e.duration.le
      (by linarith only [e.small.trans (by norm_num [cap] : cap ≤ 1)] : 3*ω ≤ 3)
      (le_refl (-0.8))
    rw [hy.finish,V,add_right_comm,add_sub_right_comm,add_sub_cancel_left]
    exact (abs_add_le _ _).trans (by linarith only [ha.le,hz.linear.1,hz.quadratic.1])
  let V₀ := V q (r T) (w T)
  have hV : 0 < V₀ := (Ew_pos _ _).trans_le hs
  have hd : |P q (y T)-V₀| ≤ Ew (-0.01) T*V₀/2 := by
    rw [abs_sub_comm]
    have he : Ew (-0.8) T = Ew (-0.78) T * Ew (-0.01) T * Ew (-0.01) T := by
      rw [← Ew_add,← Ew_add]; norm_num
    rw [he] at hw
    have hg : Ew (-0.01) T ≤ V₀ := hs
    linarith only [hw,mul_le_mul_of_nonneg_right ht (sq_nonneg (Ew (-0.01) T)),
      mul_le_mul_of_nonneg_left hg (Ew_pos (-0.01) T).le,sq_nonneg (Ew (-0.01) T)]
  have ha : |P q (y T)-V₀| ≤ V₀/2 := hd.trans (by
    unfold Ew
    linarith only [mul_le_of_le_one_left hV.le (Real.exp_le_one_iff.mpr
      (show (-0.01:ℝ)*T ≤ 0 by linarith only [e.duration]))])
  have hp : 0 < P q (y T) := by linarith only [(abs_le.mp ha).1,hV]
  refine ⟨y,e,hy,hp,?_⟩
  rw [abs_sub_comm]
  exact (exp_gap hV hp ha).trans ((div_le_iff₀ hV).mpr (by linarith only [hd]))

end DH5.Line.Lane
end
