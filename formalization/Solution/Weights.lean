module

public import Solution.Trials

/-! ### Uniform estimate for the polynomial prefactor -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Chart Exterior

def coeffDiff (p : Params) (u : Cuts) :=
  p.a₁/3*(1-p.δ*(u.r+u.l))-Exterior.slope p*p.δ*u.r*u.l

namespace Sharp
open Infinity Chart
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m f g : ℝ → ℝ}
    (h : Sharp p c C u z m f g)
include h

theorem coeff : |coeffDiff p u| ≤ u.w^6*u.l := by
  have ht := h.joins.outlet
  have hp := h.joins.pos
  have hr := h.joins.ends.r_pos
  have hd := ht.field.delta
  have hw := h.joins.precision
  have h₁ := (div_le_iff₀ ht.t_pos).mp ht.scale
  have ha := (a₁ p).trans (h₁.trans (mul_le_mul_of_nonneg_left h.joins.t_lt.le hw.1.le))
  have hh : 64*p.δ ≤ u.w^6 := by linarith only [ht.tail,abs_nonneg p.a₂]
  have hh' : |1-p.δ*(u.r+u.l)| ≤ 1 := by
    have he : u.r+u.l ≤ 4 := by linarith only [h.joins.order,h.joins.range.2]
    rw [abs_le]
    constructor <;> linarith only [hh,hw.2,hd,mul_le_mul_of_nonneg_left he hd.le,
      mul_pos hd (add_pos hr hp)]
  have hx := mul_le_mul h.joins.slope_bounds.2.le h.joins.range.2 hr.le (by norm_num)
  have hb : 0 < Exterior.slope p*p.δ*u.r*u.l := by
    have := h.joins.ends.slope_pos
    positivity
  unfold coeffDiff
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [ha,mul_le_of_le_one_right (div_nonneg (abs_nonneg p.a₁) (by norm_num : (0:ℝ) ≤ 3)) hh',
    mul_le_mul_of_nonneg_right hx (mul_pos hd hp).le,
    mul_le_mul_of_nonneg_right hh hp.le,mul_pos hd hp]

theorem weight_bound : |weight p u - 1| ≤ 32*u.w^6*delta p c C u := by
  have hl := (h.joins.linear (right_mem_Icc.mpr h.joins.order.le)).1
  have hr : 1/4 ≤ L₀ p u.r := by linarith only [hl,h.joins.range.1]
  have hR : 0 < L₀ p u.r := (by norm_num : (0:ℝ)<1/4).trans_le hr
  have hP := h.joins.P_pos
  have hn := mul_pos hR hP
  have hh : weight p u-1 = coeffDiff p u*(u.r-u.l)/(L₀ p u.r*P p u.l) := by
    unfold weight Exterior.h
    field_simp
    unfold coeffDiff L₀ P
    ring
  rw [hh,abs_div,abs_of_pos hn,abs_mul,abs_of_pos (sub_pos.mpr h.joins.order),div_le_iff₀ hn]
  have he : u.r-u.l ≤ 4*delta p c C u := by linarith only [h.short,h.shift.2]
  have hv := mul_le_mul hr h.joins.P_lower.1 (mul_pos (by norm_num) h.joins.pos).le hR.le
  have hx := mul_pos h.joins.precision.1 h.delta_pos
  linarith only [mul_le_mul h.coeff he (sub_nonneg.mpr h.joins.order.le)
    (mul_pos h.joins.precision.1 h.joins.pos).le,mul_le_mul_of_nonneg_left hv hx.le,
    mul_pos hx h.joins.pos]

end Sharp

namespace Trial
open Infinity Chart
variable {l : Filter ℕ} {p : ℕ → Params} {c : ℕ → ℝ} {C : ℕ → Orbit}
    {u : ℕ → Cuts} {z m f g : ℕ → ℝ → ℝ} {s : ℝ} (h : Trial l p c C u z m f g s)
include h

theorem weight_rel : Relative l (gap p c C u) (fun i => weight (p i) (u i)) := by
  have ht := (h.small.pow 6).const_mul 32
  rw [zero_pow (by decide : 6 ≠ 0),mul_zero] at ht
  exact Relative.estimate h.distances ht (h.sharp.mono fun _ hi => hi.weight_bound)

end Trial

end DH5.Guide
end
