module

public import Solution.OuterJet

/-! ### Integration of the weighted variational estimates down to a moving positive endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open intervalIntegral

variable {s b K : ℝ} {g h : ℝ → ℝ}

theorem sqrt_amplitude (hs : 0 < s) (hb : s ≤ b) (hc : Continuous g)
    (hg : ∀ x ∈ Icc s b, x*g x ≤ 1/2) :
    amplitude g s b ^ 2 ≤ b/s := by
  have hp (x) (hx : x ∈ uIcc s b) : 0 < x := hs.trans_le ((uIcc_of_le hb) ▸ hx : x ∈ Icc s b).1
  have hj : ContinuousOn (fun x => 1/x) (uIcc s b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne')
  have hh := integral_mono_on (μ := MeasureTheory.volume) hb ((hc.const_mul 2).intervalIntegrable _ _)
    hj.intervalIntegrable (fun x hx => (le_div_iff₀ (hs.trans_le hx.1)).mpr
      (by linarith only [hg _ hx]))
  rw [integral_one_div (fun hx => (hp _ hx).ne rfl),integral_const_mul] at hh
  rw [amplitude,sq,← Real.exp_add,← two_mul]
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (div_pos (hs.trans_le hb) hs))

theorem weighted_distortion (hs : 0 < s) (hb : s ≤ b) (hc : Continuous g)
    (hd : Continuous h) (hg : ∀ x ∈ Icc s b, x*g x ≤ 1/2)
    (hh : ∀ x ∈ Icc s b, |x^3*h x| ≤ K) : |s^2*distortion g h s b| ≤ K := by
  have hk := (abs_nonneg _).trans (hh _ (left_mem_Icc.mpr hb))
  have hp (x) (hx : x ∈ uIcc s b) : 0 < x := hs.trans_le ((uIcc_of_le hb) ▸ hx : x ∈ Icc s b).1
  have ha : Continuous (amplitude g s) :=
    (continuous_primitive (μ := MeasureTheory.volume) hc.intervalIntegrable s).rexp
  have hj : ContinuousOn (fun x => K*s/x^2) (uIcc s b) :=
    continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (hp x hx).ne')
  have hu := hj.intervalIntegrable (μ := MeasureTheory.volume)
  have hf : ∫ x in s..b, K*s/x^2 = -(K*s)*b⁻¹ - -(K*s)*s⁻¹ := by
    apply integral_eq_sub_of_hasDerivAt _ hu
    intro x hx
    convert! ((hasDerivAt_id' x).inv (hp _ hx).ne').const_mul (-(K*s)) using 1
    ring
  rw [distortion,← integral_const_mul]
  apply (abs_integral_le_integral_abs hb).trans
  apply le_trans (integral_mono_on hb (((hd.mul ha).const_mul _).abs.intervalIntegrable _ _) hu ?_)
  · rw [hf,show -(K*s)*s⁻¹ = -K by field_simp]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hk hs.le))
      (inv_nonneg.mpr (hs.le.trans hb))]
  intro x hx
  have hx' := hs.trans_le hx.1
  have he := sqrt_amplitude hs hx.1 hc (fun y hy => hg y ⟨hy.1,hy.2.trans hx.2⟩)
  have hw : amplitude g s x ≤ x/s := by
    have h₁ : 1 ≤ x/s := (one_le_div hs).mpr hx.1
    nlinarith only [he,h₁,sq_nonneg (amplitude g s x - 1)]
  have ht := hh x hx
  rw [abs_mul,abs_pow,abs_of_pos hx'] at ht
  rw [Pi.mul_apply,abs_mul,abs_mul,abs_of_pos (show 0 < amplitude g s x from Real.exp_pos _),
    abs_of_pos (sq_pos_of_pos hs)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (abs_nonneg _)) (sq_nonneg _))
  field_simp
  linarith only [ht]

end DH5.Scalar
end
