module

public import Solution.LaneEnvelope

/-! ### An invariant cone for derivatives in the initial abscissa -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def ratio (a b : ℝ → ℝ) (t : ℝ) := b t/a t

variable {q : Data} {u T t : ℝ} {r w j a b n f : ℝ → ℝ}
namespace Jacobi
variable (e : Jacobi q u T r w j a b n f) (hb : |b 0| ≤ tiny)
include e hb

theorem cone : ∀ t ∈ Icc 0 T, 0 ≤ a t^2-100000000*b t^2 := by
  apply Outward.guard (z := fun t => a t^2-100000000*b t^2)
    (fun s hs => ((e.da hs).fun_pow 2).sub (((e.db hs).fun_pow 2).const_mul 100000000))
  · rw [e.x₀]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,tiny] at hh
    linarith only [hh]
  intro s hs he
  have ha : a s^2 = 100000000*b s^2 := sub_eq_zero.mp he
  have hh : 0 < b s^2 := by
    apply sq_pos_of_ne_zero
    intro h
    have h' : a s = 0 := by simp [h] at ha; exact ha
    have hd := e.pos hs
    simp [det,h,h'] at hd
  have hm : |a s*b s| ≤ 10000*b s^2 := by
    rw [abs_le]
    constructor <;> linarith only [ha,sq_nonneg (a s+10000*b s),sq_nonneg (a s-10000*b s)]
  have h := e.strip s hs
  have h₁ := mul_le_mul h.width.1 hm (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul h.jac.2 hm (abs_nonneg _) (by norm_num [tiny])
  rw [← abs_mul] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.jac.1) hh.le
  have h₄ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.radial.2.1) (sq_nonneg (a s))
  unfold tiny at h₂ h₃ h₄
  norm_num
  linarith only [ha,hh,(le_abs_self _).trans h₁,(le_abs_self _).trans h₂,h₃,h₄]

theorem positive (ht : t ∈ Icc 0 T) : 0 < a t := by
  by_contra! hn
  have hc : ContinuousOn a (Icc 0 t) := fun _ hi =>
    (e.da ⟨hi.1,hi.2.trans ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨s,hs,ha⟩ := intermediate_value_Icc' ht.1 hc
    ⟨hn,by rw [e.x₀]; exact zero_le_one⟩
  have hi : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
  have hb' : b s = 0 := by
    have hh := e.cone hb s hi
    rw [ha] at hh
    nlinarith
  have hd := e.pos hi
  simp [det,ha,hb'] at hd

theorem slim (ht : t ∈ Icc 0 T) : |ratio a b t| ≤ 1/10000 := by
  rw [ratio,abs_div,abs_of_pos (e.positive hb ht),div_le_iff₀ (e.positive hb ht)]
  apply le_of_sq_le_sq _ (by have := e.positive hb ht; positivity)
  rw [sq_abs]; linarith only [e.cone hb _ ht]

theorem log_d (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => Real.log (a t))
      (-Vr q (r t) (w t)-Vw q (r t) (w t)*ratio a b t) t := by
  have ha := e.positive hb ht
  convert! (e.da ht).log ha.ne' using 1
  unfold ratio; field_simp

theorem riccati (ht : t ∈ Icc 0 T) :
    HasDerivAt (ratio a b)
      (Wr q (r t) (w t)+(Ww q (r t) (w t)+Vr q (r t) (w t)+
        Vw q (r t) (w t)*ratio a b t)*ratio a b t) t := by
  have ha := e.positive hb ht
  convert! (e.db ht).div (e.da ht) ha.ne' using 1
  unfold ratio; field_simp; ring

theorem motion (ht : t ∈ Icc 0 T) :
    |Real.log (a t)| ≤ 0.002*t := by
  have hh := Core.oscillation (f := fun t => Real.log (a t)) (K := 0.002) ht.1 (by
    intro s hs
    have hi : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    refine ⟨_,e.log_d hb hi,?_⟩
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul]
    have he := e.strip _ hi
    exact (add_le_add he.radial.2.1 (mul_le_mul he.width.1
      (e.slim hb hi) (abs_nonneg _) (by norm_num))).trans (by norm_num [tiny]))
  rwa [e.x₀,Real.log_one,sub_zero,sub_zero,mul_comm] at hh

theorem growth (ht : t ∈ Icc 0 T) :
    Env t (a t) 1 0.002 ∧ Env t (a t)⁻¹ 1 0.002 := by
  have ha := e.positive hb ht
  have hh := abs_le.mp (e.motion hb ht)
  simp only [Env,Ew,one_mul,abs_inv,abs_of_pos ha]
  rw [← Real.log_le_log_iff ha (Real.exp_pos _),← Real.log_le_log_iff (inv_pos.mpr ha)
    (Real.exp_pos _),Real.log_inv,Real.log_exp]
  exact ⟨hh.2,by linarith only [hh.1]⟩

end Jacobi

end DH5.Line.Lane
end
