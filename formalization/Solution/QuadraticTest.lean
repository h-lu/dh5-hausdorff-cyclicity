module

public import Solution.ExactLine

/-! ### A necessary inequality on the quadratic quotient in the invariant case -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Infinity Exterior

theorem changes (p : Params) (c l r : ℝ) :
    (r-l)*gp p l = (r-l)*Q p c l+(l-c)*(Q p c r-Q p c l-p.δ*(r-l)^2) ∧
    (r-l)*gp p r = (r-l)*Q p c r+(r-c)*(Q p c r-Q p c l+p.δ*(r-l)^2) := by
  unfold gp Q
  constructor <;> ring

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
  (h : Exact p c C u z m)
include h

theorem inequality (ht : u.r-c ≤ c-u.l) :
    Q p c u.l < Exterior.h p u.l u.r * Q p c u.r := by
  let H := Exterior.h p u.l u.r
  let d := c-u.l
  let r := u.r-c
  let q := Q p c u.l
  let v := Q p c u.r
  let k := p.δ*(u.r-u.l)^2
  have hd : 0 < d := sub_pos.mpr h.lt
  have hr : 0 < r := sub_pos.mpr h.gt
  have hh : 0 < H := h.joins.ends.hp
  have he : H < 1 := h.joins.ends.hs
  have hq : 0 < q := h.qa
  have hk : 0 ≤ k := mul_nonneg h.joins.ends.delta.le (sq_nonneg _)
  have hl := h.cmp.paired
  simp only [Row.Strict,row] at hl
  rw [(changes p c u.l u.r).1,(changes p c u.l u.r).2,factor p c u.l,factor p c u.r,
    h.zero,zero_add,zero_add] at hl
  change 3*(-((u.l-c)*q)-r*v*H^3) < H^2*((u.r-u.l)*v+r*(v-q+k)-3*(r*v)) -
    H*((u.r-u.l)*q+(u.l-c)*(v-q-k)+3*((u.l-c)*q)) at hl
  rw [show u.r-u.l = d+r by unfold d r; ring,show u.l-c = -d by unfold d; ring] at hl
  have h₁ : 0 ≤ H*(d-r)+d+3*r*H^2 := by
    have hv : r ≤ d := ht
    exact add_nonneg (add_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hv)) hd.le)
      (by positivity)
  have h₂ : 0 ≤ H*k*(d-H*r) :=
    mul_nonneg (mul_nonneg hh.le hk) (sub_nonneg.mpr ((mul_le_of_le_one_left hr.le he.le).trans ht))
  by_contra! hn
  have h₃ := mul_le_mul_of_nonneg_left (show H*v ≤ q from hn) h₁
  linarith only [hl,h₂,h₃,mul_pos (mul_pos (sub_pos.mpr he) hd) hq,
    mul_pos (mul_pos (mul_pos (sub_pos.mpr he) hh) hr) hq]

end Exact

end DH5.Guide
end
