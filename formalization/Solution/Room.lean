module

public import Solution.Outlet

/-! ### Relative polynomial estimates above the horizontal scale -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope

variable {p : Params} {C : Orbit} {t s u w v : ℝ}

namespace Room
variable (h : Room p t w)
include h

theorem pow : w^6 ≤ w :=
  pow_le_of_le_one h.pos.le (h.small.trans (by norm_num)) (by decide)

theorem le : μ p ≤ t := by
  have hh := (h.scale.trans h.pow).trans (h.small.trans (by norm_num : (1:ℝ)/1024 ≤ 1))
  rwa [div_le_iff₀ h.t_pos,one_mul] at hh

theorem size (hu : u ∈ Icc t 64) :
    |p.a₀/u^2| ≤ w^6 ∧ |p.a₁/u| ≤ w^6 ∧ |p.a₂| + p.δ*u ≤ w^6 := by
  have hp := h.t_pos.trans_le hu.1
  have hm := (div_le_div_of_nonneg_left h.field.scale.le h.t_pos hu.1).trans h.scale
  rw [abs_div,abs_pow,abs_of_pos hp,abs_div,abs_of_pos hp]
  refine ⟨?_,(div_le_div_of_nonneg_right (a₁ p) hp.le).trans hm,
    (add_le_add_right (mul_le_mul_of_nonneg_left hu.2 h.field.delta.le) _).trans h.tail⟩
  apply (div_le_div_of_nonneg_right (a₀ p) (sq_nonneg u)).trans
  rw [← div_pow,sq]
  exact (mul_le_of_le_one_right (div_nonneg h.field.scale.le hp.le)
    ((hm.trans h.pow).trans (h.small.trans (by norm_num)))).trans hm

theorem G_bound (hu : u ∈ Icc t 64) : |G p u| ≤ 3*w^6*u^2 := by
  have hp := h.t_pos.trans_le hu.1
  obtain ⟨h₀,h₁,h₂⟩ := h.size hu
  rw [abs_div,abs_pow,abs_of_pos hp,div_le_iff₀ (by positivity)] at h₀
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at h₁
  unfold G
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  apply le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _)
  simp only [abs_mul,abs_pow,abs_of_pos hp,abs_of_pos h.field.delta]
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ hp.le,mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]

theorem gp_bound (hu : u ∈ Icc t 64) : |gp p u| ≤ 4*w^6*u := by
  have hp := h.t_pos.trans_le hu.1
  obtain ⟨_,h₁,h₂⟩ := h.size hu
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at h₁
  unfold gp
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  simp only [abs_mul,abs_pow,abs_of_pos hp,abs_of_pos h.field.delta,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp.le,mul_nonneg (abs_nonneg p.a₂) hp.le]

theorem rise_bound (hu : u ∈ Icc t 64) (hv : 0 < v) (hb : v ≤ w*u^2) :
    u/2 ≤ rise p u v ∧ LogSlope.gap p u v ≤ 5*w*u^2 := by
  have hp := h.t_pos.trans_le hu.1
  obtain ⟨h₁,h₂,_,h₃,_⟩ := h.field.data ⟨h.le.trans hu.1,hu.2⟩
  have h₄ := (neg_le_abs _).trans (h.G_bound hu)
  unfold rise LogSlope.gap
  constructor
  · have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul h.small hu.2 hp.le (by norm_num)) hp.le
    linarith only [hb,hh,h₂,mul_le_of_le_one_left hv.le h₃,hp]
  linarith only [h₄,hb,mul_le_mul_of_nonneg_right h₁ hv.le,
    mul_le_mul_of_nonneg_right h.pow (sq_nonneg u)]

end Room

end DH5.Infinity
end
