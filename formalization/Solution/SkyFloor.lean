module

public import Solution.SkyBounds

/-! ### Lower bounds for the radial weight and the logarithmic velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Sky.Zone

variable {p : Params} {c M δ s : ℝ} {Γ : Orbit} (e : Zone p c Γ M δ)
include e

theorem height (hs : s ∈ Icc (-M) (-1/2)) :
    Real.exp (graph p c Γ (-M)) * (δ^4/4) ≤
    Real.exp (graph p c Γ s) * quad p c s ^ 2 := by
  have hδ := e.pos
  have hc : Continuous (graph p c Γ) := continuous_iff_continuousAt.mpr
    fun t => (ode e.root e.mark t).continuousAt
  apply guard (u := fun t => Real.exp (graph p c Γ t)*quad p c t ^ 2) hs.1
    (by unfold quad; fun_prop)
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h₁ : 1 ≤ (-M-center p c)^2/2 := by
      have ht : 2 ≤ M+center p c := by linarith only [e.width,e.loc.1]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ht 2]
    exact (show δ^4/4 ≤ 1^2 by
      linarith only [pow_le_pow_left₀ hδ.le e.small 4]).trans
        (pow_le_pow_left₀ zero_le_one (h₁.trans (e.bound _)) 2)
  intro t ht he
  have ht' : t ∈ Icc (-M) (-1/2) := ⟨ht.1,ht.2.le.trans hs.2⟩
  have hb := e.growth ht' he.ge
  have hh := Real.exp_le_exp.mpr (e.up ht'.1 ht'.2)
  have hq := positive e.root t
  have h₁ : quad p c t ^ 2 ≤ δ^4/4 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (graph p c Γ (-M)))
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq he
  have h₂ : quad p c t ≤ δ^2/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₁]
  have h₃ : -(t-center p c) ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    linarith only [h₂,e.bound t]
  have hx : HasDerivAt (quad p c) (2*k p c*(t-center p c)) t := by
    rw [funext (complete e.root)]
    convert! ((((hasDerivAt_id' t).sub_const (center p c)).fun_pow 2).const_mul
      (k p c)).add_const (diff p c/(4*k p c)) using 1
    ring
  refine ⟨_,((ode e.root e.mark t).exp.mul (hx.fun_pow 2)),?_⟩
  have hn : 0 < F p c t (graph p c Γ t)*quad p c t + 4*k p c*(t-center p c) := by
    linarith only [hb,mul_le_mul_of_nonneg_right e.coeff.2 hδ.le,
      mul_le_mul_of_nonneg_left h₃ (Sky.pos e.root).le,hδ]
  convert mul_pos (mul_pos (Real.exp_pos (graph p c Γ t)) hq) hn using 1
  ring

theorem fast (hs : s ∈ Icc (-M) (-1/2)) :
    16*δ ≤ F p c s (graph p c Γ s)*quad p c s := e.growth hs (e.height hs)

theorem far (hs : -1/2 ≤ s) :
    1/32 ≤ quad p c s ∧ 1/32 ≤ lin p c s := by
  have hx : 1/4 ≤ s-center p c := by linarith only [hs,e.loc.2]
  have hy : 1/4 ≤ s+1+h p c := by linarith only [hs,(abs_le.mp e.close).1]
  refine ⟨?_,?_⟩
  · linarith only [e.bound s,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hx 2]
  unfold lin
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hy 2,sq_nonneg p.ε]

theorem slow (hs : s ∈ Icc (-1/2) M) (r : ℝ) :
    -(64*M) ≤ F p c s r := by
  have hm : 0 < M := by linarith only [e.width]
  obtain ⟨hq,hl⟩ := e.far hs.1
  rw [F,le_div_iff₀ (speed e.root s r),den,num]
  linarith only [mul_le_mul_of_nonneg_left hq (mul_pos hm (Real.exp_pos r)).le,
    mul_le_mul_of_nonneg_left hl hm.le,hs.2,e.width,(abs_le.mp e.close).2,
    mul_le_mul_of_nonneg_right hs.2 (Real.exp_pos r).le,mul_pos hm (Real.exp_pos r)]

theorem loss (hs : s ∈ Icc (-1/2) M) :
    graph p c Γ (-1/2)-128*M^2 ≤ graph p c Γ s := by
  have hh := rise hs.1 (fun t _ => ode e.root e.mark t)
    (fun t ht => e.slow ⟨ht.1,ht.2.trans hs.2⟩ _)
  have hm : 0 < M := by linarith only [e.width]
  have hv : s-(-1/2) ≤ 2*M := by linarith only [e.width,hs.2]
  linarith only [hh,mul_le_mul_of_nonneg_right hv hm.le]

end DH5.Line.Sky.Zone
end
