module

public import Solution.SideMotion

/-! ### Relative secant accuracy at the outgoing cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Chart Track

structure SideControl (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) : Prop where
  small : size u ≤ 1/16
  fine : ∀ t ∈ Icc 0 (T C u), Btm p c C u t
  control : Control (Left.A p (V C u.s)) (Left.B p) u.out.x (T C u) (Real.sqrt u.w)

theorem side_control {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} {u : ℕ → Cuts}
    (h : Series p C u) (hc : Tendsto c atTop (𝓝 1)) :
    ∀ᶠ i in atTop, G (p i) (c i) = 0 → SideControl (p i) (c i) (C i) (u i) := by
  have hh := Left.control h.data.bad.toSequence h.small
    (h.joined.mono fun _ hi => hi.outlet) (h.joined.mono fun _ hi => hi.exit.arc)
  filter_upwards [(size_lim h).eventually_lt_const (by norm_num : (0:ℝ)<1/16),
    side_uniform h hc,hh] with i hi hj hk hz
  exact ⟨hi.le,hj hz,hk⟩

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} {t : ℝ}
    (h : Exact p c C u z m)
include h

theorem height_side (ht : 0 ≤ t) : |Vt C u t/J p c| ≤ Track.decay (size u) t := by
  have hv := pos_V h.joins.orbit.2 u.s
  have hs := h.joins.outlet.s_pos
  have hw := h.joins.outlet.pos
  have hh : u.w ≤ Real.sqrt (Real.sqrt u.w) := by
    have he := h.joins.outlet.small.trans (by norm_num : (1:ℝ)/1024≤1)
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    exact sq_le (sq_nonneg _) ((sq_le hw.le he).trans he) |>.trans (sq_le hw.le he)
  rw [Vt,abs_of_pos (div_pos (Upper.height_pos hv t) h.ref.hj),div_le_iff₀ h.ref.hj,
    Upper.height,h.joins.outlet.hit,Track.decay,mul_right_comm (size u)]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith only [ht])) (Real.exp_pos _).le
    (mul_nonneg (by unfold size; positivity) h.ref.hj.le)
  unfold size
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h.joins.outlet.upper 2) hw.le,
    mul_le_mul_of_nonneg_left h.ref.j_range.1 (Real.sqrt_nonneg (Real.sqrt u.w)),hh]

theorem side_comparison {w : ℝ → ℝ} (hc : SideControl p c C u)
    (hm : Motion (Left.A p (V C u.s)) u.out.x (T C u) w) :
    |delta p c C u/(c-u.l)-1| ≤ 16*size u ∧
    |(u.s*w 0/(u.l*Left.B p u.out.pos) - delta p c C u/(c-u.l))/(c-u.l)| ≤ 16*(34*size u) := by
  let f := fun t => X u t-side p c (Vt C u t)
  let g := fun t => Z u t-c
  have tr := h.joins.exit.transit
  have hv : 0 < size u := mul_pos (by norm_num) (Real.sqrt_pos.mpr
    (Real.sqrt_pos.mpr h.joins.outlet.pos))
  have he : X u (T C u) = u.t := by
    unfold X T; rw [h.joins.exit.arc.terminal,Real.exp_log h.joins.center.pos]
  have hf : Z u (T C u) = u.t := by unfold Z T; rw [tr.last]; exact he
  have hi : 128*Real.sqrt u.w ≤ size u := by nlinarith only [size_sq u,hc.small,hv]
  have hj : Secant f g (fun t => X u t*w t) (fun t => Z u t*Left.B p (u.out.y t))
      (fun t => M₀ p c (X u t) (Vt C u t)) (fun t => M₀ p c (Z u t) 0)
      (fun t => M₁ p c (X u t) (Vt C u t)) (fun t => M₁ p c (Z u t) 0) (T C u) (size u) := by
    refine ⟨tr.time.le,hv,hc.small,fun _ ht => (sub_neg.mpr
      ((h.Z_range ht).2.trans_lt h.lt)).ne,fun _ ht => mul_ne_zero (Real.exp_pos _).ne' (tr.ne _ ht),
      ?_,fun _ ht => h.Z_d ht,?_,fun _ ht => h.Z_var ht,?_,fun _ ht => (hc.fine _ ht).error,?_,?_,?_⟩
    · intro t ht
      have hh := (h.joins.exit.arc.data t ht).2
      exact side_d h.root h.zero (show 0 < LogSlope.rise p (X u t) (Vt C u t) from hh.1).ne' hh.2.2
    · intro t ht
      have hh := (h.joins.exit.arc.data t ht).2
      exact side_var h.root h.zero (show 0 < LogSlope.rise p (X u t) (Vt C u t) from hh.1).ne'
        hh.2.2 (hm.ode _ ht)
    · intro t ht
      apply (hc.fine _ ht).bound
      · have hl := (h.height_side ht.1).trans ((decay_le hv.le ht.1).trans hc.small)
        have hh : 0 < X u t := Real.exp_pos _
        unfold f side
        rw [abs_le]
        constructor <;> linarith only [h.ref.c_range.1,h.ref.c_range.2,hh,X_le h.joins ht,
          (abs_le.mp hl).1,(abs_le.mp hl).2]
      unfold g
      rw [abs_of_neg (sub_neg.mpr ((h.Z_range ht).2.trans_lt h.lt))]
      linarith only [h.ref.c_range.2,h.joins.center.pos,(h.Z_range ht).1]
    · unfold g
      rw [hf]
      apply le_trans _ (neg_le_abs _)
      linarith only [h.joins.outlet.lower,h.joins.outlet.upper,(abs_lt.mp h.root.1).1]
    · unfold f g side
      rw [hf,he,show u.t-(c+Vt C u (T C u)/J p c)-(u.t-c) = -(Vt C u (T C u)/J p c) by ring,abs_neg]
      exact h.height_side tr.time.le
    rw [he,hf,mul_div_mul_left _ _ h.joins.center.pos.ne']
    exact terminal_ratio tr.toProjection hc.control hm (Real.sqrt_pos.mpr h.joins.outlet.pos) hi
  have hx : X u 0 = u.s := by unfold X; rw [h.joins.exit.arc.initial,Real.exp_log h.joins.outlet.s_pos]
  have h₁ : f 0 = -delta p c C u := by simp [f,hx,Vt,Upper.height,delta]
  have h₂ : g 0 = -(c-u.l) := by rw [neg_sub]; rfl
  have h₃ := hj.ratio 0 (left_mem_Icc.mpr tr.time.le)
  have h₄ := hj.accuracy
  rw [h₁,h₂,neg_div_neg_eq,decay_zero] at h₃
  rw [h₁,h₂,neg_div_neg_eq,div_neg,abs_neg,hx] at h₄
  exact ⟨h₃,h₄⟩

end Exact

end DH5.Guide
end
