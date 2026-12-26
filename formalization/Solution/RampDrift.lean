module

public import Solution.RampSecant

/-! ### Forcing at a root and the speed within a slope neighborhood -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law.RampArea

variable {L : Law} {j δ M x z e c d : ℝ} (h : L.RampArea j δ M)
include h

theorem speed (hj : sense j) (hq : Close δ (c,e,d)) (he : |e| ≤ 1)
    (hz : Real.exp z ≤ δ) (hu : Real.exp z ≤ 1) (hx : |x-atRoot j| ≤ δ) :
    |(L.ramp j).rhs (c,e,d) z x| ≤ 2*M := by
  have hb := h.value hj hq hz hx
  rw [h.formula hj hq hz hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_signed hj,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) he).trans hb.rest)
    ((mul_le_of_le_one_left (abs_nonneg _) hu).trans hb.first)

theorem drift (hj : sense j) (hq : Close δ (c,e,d)) (he : 0 < e) (he' : e ≤ 1)
    (hz : Real.exp z ≤ δ) :
    |(L.ramp j).rhs (c,e,d) z (root j c)| ≤ 2*M*Real.exp z+e*M*|d| := by
  have hi := (abs_signed hj z).trans_le hz
  have hx := (root_dist j c).trans hq.1
  have hf := (h.value hj hq hz hx).first
  have hh := (h.lip (((c,e,d),signed j z),root j c) (((c,e,0),0),root j c)
    (mem_patch.mpr ⟨⟨hq,hi⟩,hx⟩) (mem_patch.mpr ⟨⟨hq.flat,by simpa using h.small.le⟩,hx⟩)).1
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Prod.dist_eq,tilt_dist,
    Real.dist_eq,sub_zero,abs_signed hj] at hh
  simp only [uncurry_apply_pair,root_zero,sub_zero] at hh
  rw [h.formula hj hq hz hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_signed hj,abs_of_pos he]
  have hv := hh.trans (mul_le_mul_of_nonneg_left (max_le
    (le_add_of_nonneg_right (Real.exp_pos z).le) (le_add_of_nonneg_left (abs_nonneg d))) h.pos.le)
  have hl := mul_le_mul_of_nonneg_left hf (Real.exp_pos z).le
  dsimp only at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hv he.le,
    mul_le_of_le_one_left (mul_nonneg h.pos.le (Real.exp_pos z).le) he']

end DH5.Three.Law.RampArea
end
