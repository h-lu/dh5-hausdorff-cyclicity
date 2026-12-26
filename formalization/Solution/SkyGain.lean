module

public import Solution.SkyFloor

/-! ### The exponential gain over the upper arc -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Sky

def floor (M δ : ℝ) := min (δ^4/4) (Real.exp (-(128*M^2))*(1/32)^2)

theorem floor_pos (M : ℝ) {δ : ℝ} (hd : 0 < δ) : 0 < floor M δ := by
  unfold floor; positivity

namespace Zone
variable {p : Params} {c M δ s : ℝ} {Γ : Orbit} (e : Zone p c Γ M δ)
include e

theorem weighted (hs : s ∈ Icc (-M) M) :
    Real.exp (graph p c Γ (-M)) * floor M δ ≤
    Real.exp (graph p c Γ s) * quad p c s^2 := by
  rcases le_total s (-1/2) with ht|ht
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans
      (e.height ⟨hs.1,ht⟩)
  have hv := e.loss (s := s) ⟨ht,hs.2⟩
  have hh := e.up (show -M ≤ -1/2 by linarith only [e.width]) le_rfl
  have he : graph p c Γ (-M)+ -(128*M^2) ≤ graph p c Γ s := by linarith only [hv,hh]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr he)
    (pow_le_pow_left₀ (by norm_num) (e.far ht).1 2) (sq_nonneg _) (Real.exp_pos _).le

theorem errors (hs : s ∈ Icc (-M) M) :
    Real.exp (graph p c Γ (-M))*|Fr p c s (graph p c Γ s)| ≤ |error p c s|/floor M δ := by
  have hp := floor_pos M e.pos
  have hq := positive e.root s
  apply (mul_le_mul_of_nonneg_left (Fr_le e.root _ _) (Real.exp_pos _).le).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_left (e.weighted hs) (abs_nonneg (error p c s))]

theorem gain {K : ℝ} (he : 0 < p.ε) (ht : p.ε ≤ 1/4) (hk : 0 < K)
    (hw : diff p c ≤ K*p.ε^2) :
    16*δ/(K+2) ≤ p.ε*(graph p c Γ M-graph p c Γ (-M)+128*M^2) := by
  let a := center p c
  have ha : -M ≤ a := by unfold a; linarith only [e.loc.1,e.width]
  have hb : a+p.ε ≤ -1/2 := by unfold a; linarith only [e.loc.2,ht]
  have hf (s) (hs : s ∈ Icc a (a+p.ε)) :
      16*δ/((K+2)*p.ε^2) ≤ F p c s (graph p c Γ s) := by
    have hi : s ∈ Icc (-M) (-1/2) := ⟨ha.trans hs.1,hs.2.trans hb⟩
    have hh := e.fast hi
    have hq : quad p c s ≤ (K+2)*p.ε^2 := by
      rw [complete e.root]
      have hv : diff p c/(4*k p c) ≤ diff p c := div_le_self (strict e.root).le
        (by linarith only [e.coeff.1])
      have hc : s-a ≤ p.ε := by linarith only [hs.2]
      have hn := pow_le_pow_left₀ (sub_nonneg.mpr hs.1) hc 2
      unfold a at hn
      linarith only [mul_le_mul e.coeff.2 hn (sq_nonneg _) (by norm_num),hw,hv]
    rw [div_le_iff₀ (by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_left hq (nonneg_of_mul_nonneg_left
      ((mul_pos (by norm_num) e.pos).le.trans hh) (positive e.root _)))
  have hp := rise (le_add_of_nonneg_right he.le) (fun t _ => ode e.root e.mark t) hf
  rw [add_sub_cancel_left,← mul_div_assoc] at hp
  have h₁ : p.ε*(16*δ)/((K+2)*p.ε^2) = (16*δ/(K+2))/p.ε := by field_simp
  rw [h₁,div_le_iff₀ he] at hp
  have h₂ := e.up ha (by linarith only [hb,he])
  have h₃ := e.up hb le_rfl
  have h₄ := e.loss (s := M) ⟨by linarith only [e.width],le_rfl⟩
  rw [mul_comm p.ε]
  exact hp.trans (mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃,h₄]) he.le)

end Zone

end DH5.Line.Sky
end
