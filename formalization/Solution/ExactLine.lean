module

public import Solution.Secant

/-! ### Position of the invariant line relative to the projected endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Infinity

def delta (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) := side p c (V C u.s)-u.s

structure Exact (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (z m : ℝ → ℝ) : Prop where
  cmp : Compared p C u z m
  good : Ready p c C u
  zero : G p c = 0

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
  (h : Exact p c C u z m)
include h

theorem ref : Reference p c C u := h.good.toReference
theorem joins : Joined p C u := h.ref.joined
theorem root : LSimple p c := h.ref.root

theorem lt : u.l < c := lt_of_not_ge fun hi => (h.joins.left _ hi).ne h.zero
theorem gt : c < u.r := lt_of_not_ge fun hi => (h.joins.right _ hi).ne' h.zero

theorem qa : 0 < Q p c u.l := by
  have hh := h.joins.left _ le_rfl
  rw [factor p c u.l,h.zero,zero_add] at hh
  exact pos_of_mul_neg_right hh (sub_nonpos.mpr h.lt.le)

theorem qb : 0 < Q p c u.r := by
  have hh := h.joins.sharp
  rw [factor p c u.r,h.zero,zero_add] at hh
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr h.gt.le)

theorem e_eq : u.r-c = u.r*c*e p c u := by
  have ht := (h.joins.estimate.location.2.trans (by norm_num : (-1:ℝ)/2<0)).ne
  have hc := h.ref.pos
  unfold e limitPoint high Cuts.r Upper.r Track.Shot.pos
  unfold Track.Shot.pos at ht
  field_simp; ring

theorem e_pos : 0 < e p c u := pos_of_mul_pos_right
  (h.e_eq ▸ sub_pos.mpr h.gt : 0 < u.r*c*e p c u) (mul_pos h.joins.ends.r_pos h.ref.pos).le

theorem d_shift :
    |d p c C u/e p c u-1| ≤ 48*width C u := by
  have hh := h.good.transport
  rw [h.zero,abs_zero,mul_zero,add_zero,abs_of_pos h.e_pos] at hh
  rw [show d p c C u/e p c u-1 = (d p c C u-e p c u)/e p c u by rw [sub_div,div_self h.e_pos.ne'],
    abs_div,abs_of_pos h.e_pos,div_le_iff₀ h.e_pos]
  linarith only [hh]

theorem delta_eq : -offset p c (left C) u.s = J p c * delta p c C u := by
  have hj := h.ref.hj
  rw [offset,delta,side,base,left]
  field_simp; ring

theorem delta_pos : 0 < delta p c C u := by
  have hh := neg_pos.mpr (below h.root h.joins.orbit u.s)
  rw [h.delta_eq] at hh
  exact pos_of_mul_pos_right hh h.ref.hj.le

theorem response {v : ℝ → ℝ} (g : Graph p v) (a b : ℝ) :
    offset p c v b = Scalar.amplitude (stiff p c v) a b * offset p c v a := by
  apply Scalar.linear_eq (stiffness g c).continuousOn
  intro t _
  have he := distance_ode h.root g t
  rwa [h.zero,mul_zero,zero_div,add_zero] at he

theorem low_eq : Bottom.T p (low p c (-Bottom.a)) = low p c Bottom.a := by
  have hh := low_error h.root h.cmp.bottom h.ref.j_range.2 h.ref.normal h.ref.input
  rw [h.zero,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

end Exact

end DH5.Guide
end
