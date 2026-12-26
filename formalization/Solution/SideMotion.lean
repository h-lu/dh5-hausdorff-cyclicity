module

public import Solution.SideUniform

/-! ### Variational equations for actual and projected distances in ordinary slope -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Chart Track

theorem side_d {p : Params} {c a t : ℝ} {x : ℝ → ℝ} (h : LSimple p c) (hz : G p c = 0)
    (hf : LogSlope.rise p (Real.exp (x t)) (Upper.height a t) ≠ 0)
    (hx : HasDerivAt x (Left.A p a t (x t)) t) :
    HasDerivAt (fun r => Real.exp (x r)-side p c (Upper.height a r))
      (M₀ p c (Real.exp (x t)) (Upper.height a t)*(Real.exp (x t)-side p c (Upper.height a t))) t := by
  rw [← tang_eq h hz hf,← scaled_eq]
  convert! hx.exp.sub (((((hasDerivAt_id' t).neg.exp.const_mul a).div_const (J p c))).const_add c)
    using 1
  rw [show Left.A p a t = scaled p (Upper.height a t) from rfl]
  simp only [Pi.neg_apply,Upper.height]; ring

theorem side_var {p : Params} {c a t : ℝ} {x w : ℝ → ℝ} (h : LSimple p c) (hz : G p c = 0)
    (hf : LogSlope.rise p (Real.exp (x t)) (Upper.height a t) ≠ 0)
    (hx : HasDerivAt x (Left.A p a t (x t)) t)
    (hw : HasDerivAt w (deriv (Left.A p a t) (x t)*w t) t) :
    HasDerivAt (fun r => Real.exp (x r)*w r)
      ((M₀ p c (Real.exp (x t)) (Upper.height a t) +
        M₁ p c (Real.exp (x t)) (Upper.height a t)*(Real.exp (x t)-side p c (Upper.height a t)))*
        (Real.exp (x t)*w t)) t := by
  rw [← scaled_deriv h hz hf]
  convert! hx.exp.fun_mul hw using 1
  rw [show Left.A p a t = scaled p (Upper.height a t) from rfl]; ring

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} {t : ℝ}
    (h : Exact p c C u z m)
include h

theorem Z_range (ht : t ∈ Icc 0 (T C u)) : Z u t ∈ Icc u.t u.l := by
  have tr := h.joins.exit.transit
  have he : u.out.y (Left.T C u.t u.s) = Real.log u.t := tr.last.trans h.joins.exit.arc.terminal
  have hm : AntitoneOn u.out.y (Icc 0 (Left.T C u.t u.s)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := Left.B p ∘ u.out.y) (convex_Icc _ _)
      (fun t ht => (tr.ode _ ht).continuousAt.continuousWithinAt)
      (fun t ht => (tr.ode _ (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have hh := tr.oriented _ (interior_subset ht)
    rw [he] at hh
    exact (neg_of_mul_pos_left hh (sub_nonpos.mpr h.joins.exit.toLog.le)).le
  have h₁ := hm ht (right_mem_Icc.mpr tr.time.le) ht.2
  rw [he] at h₁
  exact ⟨(Real.log_le_iff_le_exp h.joins.center.pos).mp h₁,
    Real.exp_le_exp.mpr (hm (left_mem_Icc.mpr tr.time.le) ht ht.1)⟩

theorem Z_ne (ht : t ∈ Icc 0 (T C u)) :
    LogSlope.rise p (Real.exp (u.out.y t)) (Upper.height 0 t) ≠ 0 := by
  simp only [LogSlope.rise,Upper.height,zero_mul,mul_zero,sub_zero]
  exact (h.joins.exit.P_pos (h.Z_range ht)).ne'

theorem Z_d (ht : t ∈ Icc 0 (T C u)) :
    HasDerivAt (fun r => Z u r-c) (M₀ p c (Z u t) 0*(Z u t-c)) t := by
  have hd := h.joins.exit.transit.ode _ ht
  rw [comp_apply,base_eq] at hd
  have hh := side_d h.root h.zero (x := u.out.y) (h.Z_ne ht)
    (by rw [show Left.A p 0 t = scaled p 0 by funext x; simp [Left.A,Upper.height,scaled]]; exact hd)
  simpa only [Upper.height,zero_mul,side,zero_div,add_zero] using! hh

theorem Z_var (ht : t ∈ Icc 0 (T C u)) :
    HasDerivAt (fun r => Z u r*Left.B p (u.out.y r))
      ((M₀ p c (Z u t) 0+M₁ p c (Z u t) 0*(Z u t-c))*(Z u t*Left.B p (u.out.y t))) t := by
  have hd := h.joins.exit.transit.ode _ ht
  have hw := h.joins.exit.transit.speed _ ht
  have he : Left.A p 0 t = Left.B p := by funext x; simp [Left.A,Upper.height,Left.B,LogSlope.gap,LogSlope.rise]
  have hh := side_var h.root h.zero (x := u.out.y) (w := Left.B p ∘ u.out.y)
    (h.Z_ne ht) (by rw [he]; exact hd) (by rw [he]; exact hw)
  simpa only [Upper.height,zero_mul,side,zero_div,add_zero,comp_apply] using! hh

end Exact

end DH5.Guide
end
