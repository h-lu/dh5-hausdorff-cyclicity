module

public import Solution.TrialErrors
public import Solution.Weights

/-! ### Collapse of the left derivative when the outgoing slope tends to zero -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

namespace Sharp
open Infinity Chart
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m f g : ℝ → ℝ}
    (h : Sharp p c C u z m f g)
include h

theorem kL_floor : Real.exp (-320) ≤ kL p c C u := by
  have ht : u.s ≤ 64 := h.joins.outlet.upper.trans (by norm_num)
  have hs : ∀ t ∈ uIcc u.s 64, |stiff p c (left C) t| ≤ 5 := by
    rw [uIcc_of_le ht]
    intro t hi
    obtain ⟨h₁,h₂⟩ := h.left_stiff hi
    rw [abs_of_nonpos h₁]
    linarith only [(abs_le.mp h₂).1,h.joins.outlet.field.eps,
      pow_le_pow_left₀ h.joins.outlet.pos.le h.joins.outlet.small 5]
  have hh := Scalar.short_integral hs
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hh
  apply Real.exp_le_exp.mpr
  linarith only [(abs_le.mp hh).1,h.joins.outlet.s_pos]

theorem lead_bound : |lead p c C u| ≤ 32*Real.sqrt u.s / Real.exp (-320) := by
  have hv : 0 < pulse p C u u.s := h.joins.outlet.sign
  have hf : 0 < fL p C u := Real.exp_pos _
  have hk : 0 < kL p c C u := Real.exp_pos _
  have hh := h.cmp.slope.2
  rw [(h.cmp.leg.leg.jets h.joins).1,mul_right_comm (16:ℝ)] at hh
  have he : pulse p C u u.s*fL p C u ≤ 16*Real.sqrt u.s :=
    le_of_mul_le_mul_right hh h.joins.outlet.s_pos
  rw [lead,abs_of_pos (mul_pos (div_pos hv h.ref.hj) (div_pos hf hk)),div_mul_div_comm,
    div_le_div_iff₀ (mul_pos h.ref.hj hk) (Real.exp_pos _)]
  have hl := mul_le_mul h.ref.j_range.1 h.kL_floor (Real.exp_pos _).le h.ref.hj.le
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-320)).le,
    mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg u.s)]

end Sharp

namespace Trial
open Infinity Chart
variable {l : Filter ℕ} {p : ℕ → Params} {c : ℕ → ℝ} {C : ℕ → Orbit}
    {u : ℕ → Cuts} {z m f g : ℕ → ℝ → ℝ} {s : ℝ} (h : Trial l p c C u z m f g s)
include h

theorem nonzero [l.NeBot] : s ≠ 0 := by
  rintro rfl
  have ht := (h.slope.sqrt.const_mul 32).div_const (Real.exp (-320))
  rw [Real.sqrt_zero,mul_zero,zero_div] at ht
  have hh : Tendsto (fun i => lead (p i) (c i) (C i) (u i)) l (𝓝 0) :=
    abs_bound_zero ht (h.sharp.mono fun _ hi => hi.lead_bound)
  have he := (hh.mul (h.negligible.lim h.distances)).mul (h.weight_rel.lim h.distances)
  rw [zero_mul,zero_mul] at he
  obtain ⟨_,hi,hj⟩ := ((he.eventually_lt_const zero_lt_one).and h.sharp).exists
  exact hi.not_ge hj.product.le

theorem left_rel [l.NeBot] : Relative l (gap p c C u)
    (fun i => fL (p i) (C i) (u i)/kL (p i) (c i) (C i) (u i)) := by
  have ht := ((h.small.pow 4).const_mul 2000000000).div (h.slope.pow 2) (pow_ne_zero _ h.nonzero)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero,zero_div] at ht
  exact Relative.logarithm h.distances ht (Eventually.of_forall fun _ =>
    div_pos (Real.exp_pos _) (Real.exp_pos _)) (h.sharp.mono fun _ hi => hi.distortion_left)

end Trial

end DH5.Guide
end
