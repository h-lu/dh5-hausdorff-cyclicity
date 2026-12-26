module

public import Solution.LeftPassage

/-! ### An exact integral and the sign on the projected left interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Left.Passage

open Chart Infinity Track intervalIntegral

variable {p : Params} {C : Orbit} {t w s : ℝ} {d : Shot} (h : Passage p C t w s d)
include h

theorem above : t < l d := by linarith only [h.location.1,h.outlet.lower,h.outlet.t_pos]

theorem toLog : Real.log t < d.pos := by
  rw [← Real.exp_lt_exp,Real.exp_log h.outlet.t_pos]
  exact h.above

theorem P_pos {u : ℝ} (hu : u ∈ Icc t (l d)) : 0 < P p u := by
  have hh : u ∈ Icc (μ p) 64 :=
    ⟨h.outlet.le.trans hu.1,hu.2.trans (by linarith only [h.location.2,h.outlet.upper])⟩
  exact (mul_pos (by norm_num) (h.outlet.t_pos.trans_le hu.1)).trans_le
    (h.outlet.field.data hh).2.1

theorem negative {u : ℝ} (hu : u ∈ Icc t (l d)) : G p u < 0 := by
  have hp := h.outlet.t_pos.trans_le hu.1
  have hi : Real.log u ∈ uIcc (d.y 0) (d.x (T C t s)) := by
    rw [h.arc.terminal,uIcc_of_ge (show Real.log t ≤ d.y 0 from h.toLog.le)]
    exact ⟨Real.log_le_log h.outlet.t_pos hu.1,(Real.log_le_iff_le_exp hp).mpr hu.2⟩
  have hj := (h.transit.between hi).1
  rw [h.arc.terminal,B,Real.exp_log hp] at hj
  have hk := neg_of_mul_pos_left hj (sub_nonpos.mpr (show Real.log t ≤ d.y 0 from h.toLog.le))
  rwa [div_lt_iff₀ (mul_pos hp (h.P_pos hu)),zero_mul] at hk

theorem integral : (∫ u in l d..t, P p u/G p u) = T C t s := by
  have hi : ContinuousOn (fun u => P p u/G p u) (Real.exp '' uIcc d.pos (Real.log t)) := by
    apply ContinuousOn.div (by unfold P; fun_prop) (by unfold G; fun_prop)
    rintro _ ⟨u,hu,rfl⟩
    rw [uIcc_of_ge h.toLog.le] at hu
    exact (h.negative ⟨by simpa [Real.exp_log h.outlet.t_pos] using Real.exp_le_exp.mpr hu.1,
      Real.exp_le_exp.mpr hu.2⟩).ne
  have hj := integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hi
  rw [Real.exp_log h.outlet.t_pos] at hj
  have he := h.transit.integral
  rw [h.arc.terminal] at he
  refine hj.symm.trans (Eq.trans ?_ he)
  exact integral_congr fun x _ => by dsimp [B]; field_simp

theorem rate :
    |step (flight C s d) (Real.log s)/B p d.pos - 1| ≤ 1048576*Real.sqrt w ∧
    |(changeRate (flight C s d) (Real.log s)-deriv (B p) d.pos)/B p d.pos| ≤ 17825792*Real.sqrt w := by
  have hc := h.transit.smooth
  have hh := h.transit.rate
  have hj := h.transit.curvature
  rw [h.arc.initial] at hc hh hj
  rw [flight,(d.rate _ hc).1,(d.rate _ hc).2]
  exact ⟨hh,hj⟩

end DH5.Left.Passage
end
