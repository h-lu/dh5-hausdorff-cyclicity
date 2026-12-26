module

public import Solution.Bottom

/-! ### Differential identities in the finite passage -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom

variable {p : Params} {C : Orbit} {t w : ℝ}

theorem g_ne (h : rootLocation p 1) (ht : |t| ≤ 1/4) : g p t ≠ 0 := by
  have hh : g p t = -homG p t (-1) := by unfold g homG; ring
  intro he
  rw [hh,neg_eq_zero] at he
  obtain ⟨hn,hv,_⟩ := (h _ _ (Or.inr (neg_ne_zero.mpr one_ne_zero))).1 he
  have he := h.slope_G hv
  rw [abs_div,abs_neg,abs_one,div_le_iff₀ (abs_pos.mpr hn)] at he
  linarith only [ht,he]

theorem g_pos (h : rootLocation p 1) (hd : 0 < p.δ) (ht : |t| ≤ 1/4) : 0 < g p t := by
  by_contra! he
  have h₀ : 0 ≤ g p (0*t) := by simpa [g] using hd.le
  have h₁ : g p (1*t) ≤ 0 := by simpa using he
  have hc : Continuous (fun s => g p (s*t)) := by unfold g; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn ⟨h₁,h₀⟩
  apply g_ne h _ he
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ht

theorem speed_deriv (p : Params) (t : ℝ) (hw : 0 < w) :
    HasDerivAt (speed p t) (g p t/w^2) w := by
  convert! ((hasDerivAt_const w (g p t)).div (hasDerivAt_id' w) hw.ne').const_sub (t^2+p.ε^2) using 1
  ring

theorem f_deriv (p : Params) (t w : ℝ) : HasDerivAt (f p t) (-(1-t)) w := by
  convert! (((((hasDerivAt_id' w).const_mul (-(1-t))).add_const 1).add_const p.a₂).sub_const
    (p.a₁*t)).add_const (p.a₀*t^2) using 1
  ring

theorem F_deriv (hw : 0 < w) (hs : 0 < speed p t w) :
    HasDerivAt (F p t) (FW p t w) w := by
  convert! (f_deriv p t w).div (speed_deriv p t hw) hs.ne' using 1
  unfold FW F
  field_simp

theorem FW_deriv (hw : 0 < w) (hs : 0 < speed p t w) :
    HasDerivAt (FW p t) (FWW p t w) w := by
  have hd : HasDerivAt (fun y => g p t/y^2) (-2*g p t/w^3) w := by
    convert! (hasDerivAt_const w (g p t)).div ((hasDerivAt_id' w).fun_pow 2) (sq_pos_of_pos hw).ne' using 1
    field_simp
    ring
  convert! (((F_deriv hw hs).mul hd).const_sub (-(1-t))).div (speed_deriv p t hw) hs.ne' using 1
  dsimp [FWW,FW]
  field_simp
  ring

def dg (p : Params) (t : ℝ) := -p.a₂ + 2*p.a₁*t - 3*p.a₀*t^2

def drift (p : Params) (t w : ℝ) := 2*t - dg p t/w + g p t/w^2 * F p t w

theorem g_deriv (p : Params) (t : ℝ) : HasDerivAt (g p) (dg p t) t := by
  have h := hasDerivAt_id' t
  convert! ((((h.const_mul p.a₂).const_sub p.δ).add
    ((h.fun_pow 2).const_mul p.a₁)).sub ((h.fun_pow 3).const_mul p.a₀)) using 1
  unfold dg; ring

theorem drift_deriv {w : ℝ → ℝ} (hw : 0 < w t) (h : HasDerivAt w (F p t (w t)) t) :
    HasDerivAt (fun r => speed p r (w r)) (drift p t (w t)) t := by
  convert! ((((hasDerivAt_id' t).fun_pow 2).add_const (p.ε^2)).sub
    ((g_deriv p t).div h hw.ne')) using 1
  unfold drift; field_simp; ring

end DH5.Bottom
end
